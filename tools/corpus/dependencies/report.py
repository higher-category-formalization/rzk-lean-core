#!/usr/bin/env python3
"""Collect diagnostic dependency evidence from pinned literate Rzk corpora."""

import argparse
from bisect import bisect_right
from collections import Counter, defaultdict
from fnmatch import fnmatchcase
import json
from pathlib import Path
import re
import subprocess

import yaml


FORMALIZATIONS = "d171b847b3e968dcc04bd3b42903b78b03f4ca1d"
UPSTREAM_SHOTT = "f3176d918c293faa42efbdda729963aba05bbf7e"
ORG_SHOTT = "76c5b0cbd3e708e7d65eddeaaaee31a09c0332ae"

MASK = re.compile(r'\{-.*?-\}|--[^\n]*|"(?:[^"\\]|\\.)*"', re.DOTALL)
DIRECTIVE = re.compile(r"(?<![\w-])#([a-zA-Z][a-zA-Z-]*)\b")
TOKEN = re.compile(r"[^\s\[\](){}:,;|\\<>#]+")
USES = re.compile(r"\buses\s*\(([^()]*)\)")
HOLE = re.compile(r"(?<![\w-])\?[^\s)\],;]*")
CHECKED = re.compile(r"^\[\s*\d+ out of \d+\s*\] Checking #(define|data|postulate|assume) (.*)$")
HUB_DECL = re.compile(r"^#(?:def|define|postulate)\s+([^\s:(]+)", re.MULTILINE)

DECLARATIONS = {
    "def": "definition", "define": "definition", "data": "datatype", "postulate": "postulate",
    "assume": "assumption", "variable": "section_variable", "variables": "section_variable",
}
IGNORED = {"lang", "set-option", "unset-option", "check", "compute", "compute-whnf", "compute-nf"}
ASSUMPTIONS = {"postulate", "assumption", "section_variable"}
FEATURES = {
    "modal": re.compile(r"[♭♯ᵒᵖ]|\b(?:mod|flip_op|inv_op)\b|(?<!\w)_(?:b|#|op)\b"),
    "recOR": re.compile(r"\brecOR\s*\("),
    "recBOT": re.compile(r"\brecBOT\b"),
    "restriction": re.compile(r"\[[^\]]*↦", re.DOTALL),
    "identity_elimination": re.compile(r"\bidJ\b"),
    "identity_type_or_path": re.compile(r"\brefl\b|(?:^|\s)=(?:_|\s)"),
    "dependent_sum": re.compile(r"Σ(?:\s|\()"),
    "shape_or_tope": re.compile(r"\b(?:CUBE|TOPE)\b|[≡≤∧∨⊤⊥ΔΛ]"),
    "auxiliary_interval": re.compile(r"[𝕀⊔⊓]|\b(?:II|sup|inf)\b"),
    "pattern_match": re.compile(r"\bmatch\b"),
}


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], stderr=subprocess.PIPE).decode()


def fenced_code(path, text):
    """Keep Rzk fences and original line numbers for the literate inputs."""
    if not path.endswith(".rzk.md"):
        return text
    language = None
    output = []
    for line in text.split("\n"):
        line = line.rstrip()
        if language is None:
            if line.startswith("```"):
                words = line[3:].split()
                if words and words[0] == "{" and len(words) > 1 and words[1].startswith("."):
                    language = words[1][1:]
                elif words and words[0].startswith("{."):
                    language = words[0][2:]
                else:
                    language = words[0] if words else "text"
            output.append("\n")
        elif line == "```":
            language = None
            output.append("\n")
        else:
            output.append(line + "\n" if language == "rzk" else "\n")
    return "".join(output)


def matching_path(path, pattern):
    """Match the pinned include globs, with ** spanning zero or more folders."""
    if not pattern:
        return not path
    if pattern[0] == "**":
        return any(matching_path(path[skipped:], pattern[1:]) for skipped in range(len(path) + 1))
    return bool(path) and fnmatchcase(path[0], pattern[0]) and matching_path(path[1:], pattern[1:])


def expanded_modules(root, repository, revision, dependencies):
    """Use include order, then lexical order within each glob, like the pinned CLI."""
    actual = git(root, "rev-parse", "HEAD").strip()
    if actual != revision:
        raise ValueError(f"{root}: expected {revision}, got {actual}")

    gaps = []
    tracked = {path: (repository, revision, path, root)
               for path in git(root, "ls-tree", "-rz", "--name-only", revision).split("\0") if path}
    for prefix, (dep_owner, expected) in dependencies.items():
        try:
            nested = git(root / prefix, "rev-parse", "HEAD").strip()
        except subprocess.CalledProcessError:
            nested = None
        if nested != expected:
            gaps.append({"kind": "missing_or_wrong_import", "path": prefix, "expected": expected, "actual": nested})
        else:
            for path in git(root / prefix, "ls-tree", "-rz", "--name-only", expected).split("\0"):
                if path:
                    tracked[f"{prefix}/{path}"] = (dep_owner, expected, path, root / prefix)

    config = yaml.safe_load(git(root, "show", f"{revision}:rzk.yaml"))
    modules = []
    seen = set()
    for pattern in config["include"]:
        files = sorted(path for path in tracked if matching_path(path.split("/"), pattern.split("/")))
        if not files:
            gaps.append({"kind": "empty_include", "pattern": pattern})
        for path in files:
            if path in seen:
                gaps.append({"kind": "repeated_module", "path": path})
                continue
            seen.add(path)
            owner, sha, subpath, git_root = tracked[path]
            text = git(git_root, "show", f"{sha}:{subpath}")
            modules.append({"path": path, "source_path": subpath, "repository": owner, "revision": sha, "text": text})
    return modules, gaps


def source_span(text, line_offsets, start, end):
    def position(offset):
        line = bisect_right(line_offsets, offset)
        return {"line": line, "column": offset - line_offsets[line - 1] + 1}

    last = start + len(text[start:end].rstrip()) - 1
    return {"start": position(start), "end": position(max(start, last))}


def parameters(header):
    """Extract parenthesized declaration annotations before the result type."""
    groups = []
    depth = 0
    for index, char in enumerate(header):
        if char == ":" and depth == 0:
            break
        if char == "(":
            if depth == 0:
                start = index + 1
            depth += 1
        if char == ")" and depth:
            depth -= 1
            if depth == 0:
                group = header[start:index]
                if ":" not in group:
                    continue
                names, annotation = group.split(":", 1)
                bound = [token.group() for token in TOKEN.finditer(names)]
                if bound:
                    groups.append({"names": bound, "annotation": " ".join(annotation.split()),
                                   "schematic_syntax": bool(re.search(r"\b(?:U|CUBE|TOPE)\b", annotation))})
    return groups


def source_events(modules):
    for module in modules:
        code = fenced_code(module["path"], module["text"])
        text = MASK.sub(lambda m: "".join("\n" if char == "\n" else " " for char in m[0]), code)
        offsets = [0, *(match.end() for match in re.finditer("\n", text))]
        commands = list(DIRECTIVE.finditer(text))
        for index, marker in enumerate(commands):
            end = commands[index + 1].start() if index + 1 < len(commands) else len(text)
            yield module, marker[1], text[marker.end():end], source_span(text, offsets, marker.start(), end), marker.end(), offsets, text


def assumption_paths(entry, entries):
    """Propagate exact-use and possible-use witnesses without claiming a complete graph."""
    paths = {}
    inherited_gaps = []
    for edge in entry["direct_edges"]:
        dependency = entries[edge["target"]]
        candidates = list(dependency["reachable_assumptions"])
        if dependency["kind"] in ASSUMPTIONS:
            candidates.append({"id": dependency["id"], "kind": dependency["kind"],
                               "name": dependency["name"], "certainty": "observed", "path": [dependency["id"]]})
        for reached in candidates:
            certainty = "observed" if edge["certainty"] == reached["certainty"] == "observed" else "possible"
            new = {**reached, "certainty": certainty, "path": [entry["id"], *reached["path"]]}
            old = paths.get(reached["id"])
            if old is None or (old["certainty"] == "possible" and certainty == "observed") or (
                old["certainty"] == certainty and len(old["path"]) > len(new["path"])
            ):
                paths[reached["id"]] = new
        if dependency["coverage_gaps"] or dependency["incomplete_through"]:
            inherited_gaps.append(dependency["id"])
    return list(paths.values()), inherited_gaps


def scan(modules, gaps):
    by_id = {}
    visible = defaultdict(list)
    sections = []
    all_events = list(source_events(modules))
    published_names = set()
    for _, command, chunk, *_ in all_events:
        if command in DECLARATIONS:
            tokens = TOKEN.findall(chunk.split(":", 1)[0])
            published_names.update(tokens if DECLARATIONS[command] in {"assumption", "section_variable"} else tokens[:1])

    def exit_section():
        _, local = sections.pop()
        for binding in local:
            visible[by_id[binding]["name"]].remove(binding)

    def finish_module(path):
        if len(sections) > 1:
            gaps.append({"kind": "unclosed_sections", "path": path, "sections": [name for name, _ in sections[1:]]})
        while sections:
            exit_section()

    path = None
    for module, command, chunk, span, offset, line_offsets, text in all_events:
        if path != module["path"]:
            finish_module(path)
            path = module["path"]
            sections.append((None, []))
        if command in IGNORED:
            continue
        if command == "section":
            names = TOKEN.findall(chunk)
            sections.append((names[0] if names else f"@{module['path']}:{span['start']['line']}", []))
            continue
        if command == "end":
            names = TOKEN.findall(chunk)
            if len(sections) == 1 or (names and names[0] != sections[-1][0]):
                gaps.append({"kind": "unmatched_section_end", "path": module["path"], "span": span})
            else:
                exit_section()
            continue
        if command not in DECLARATIONS:
            gaps.append({"kind": "unsupported_directive", "command": command, "path": module["path"], "span": span})
            continue

        kind = DECLARATIONS[command]
        tokens = TOKEN.findall(chunk.split(":", 1)[0])
        names = tokens if kind in {"assumption", "section_variable"} else tokens[:1]
        if not names:
            gaps.append({"kind": "unresolved_declaration_header", "path": module["path"], "span": span})
            continue

        header, separator, body = chunk.partition(":=")
        params = parameters(header)
        local_names = set(names) | {name for group in params for name in group["names"]}
        explicit = {}
        for group in USES.finditer(header):
            for token in TOKEN.finditer(group[1]):
                start, end = (offset + group.start(1) + pos for pos in token.span())
                explicit[token[0]] = source_span(text, line_offsets, start, end)
        edges = {}
        local_gaps = ["implicit_elaboration_and_conversion_dependencies_unavailable"]
        if kind == "datatype":
            local_gaps.append("generated_constructor_and_eliminator_identities_unavailable")
        holes = sorted(set(HOLE.findall(chunk)))
        if holes:
            local_gaps.append("unresolved_holes")

        for name, site in explicit.items():
            if visible[name]:
                target = visible[name][-1]
                edges[target] = {"target": target, "certainty": "observed", "evidence": "explicit_uses", "site": site}
            else:
                local_gaps.append(f"unresolved_uses:{name}")

        for part, code, start in [("annotation", header, offset),
                                  ("body", body if separator else "", offset + len(header) + len(separator))]:
            recorded = local_names | explicit.keys()
            for token in TOKEN.finditer(code):
                name = token[0]
                if name in recorded:
                    continue
                recorded.add(name)
                if candidates := visible.get(name):
                    target = candidates[-1]
                    if target not in edges:
                        site = source_span(text, line_offsets, start + token.start(), start + token.end())
                        edges[target] = {"target": target, "certainty": "possible", "evidence": part, "site": site}
                elif name in published_names:
                    local_gaps.append(f"name_not_visible_in_scan:{name}")

        for name in names:
            identity = f"{module['repository']}@{module['revision']}:{module['source_path']}:{span['start']['line']}:{name}"
            entry = {
                "id": identity, "name": name, "kind": kind, "section_path": [name for name, _ in sections[1:]],
                "source": {k: module[k] for k in ("repository", "revision", "source_path", "path")},
                "span": span, "parameters": params, "holes": holes, "header": " ".join(header.split()),
                "parameter_scope": ("section" if len(sections) > 1 else "module") if kind in {"assumption", "section_variable"} else None,
                "extensions": [feature for feature, match in FEATURES.items() if match.search(chunk)],
                "direct_edges": list(edges.values()), "coverage_gaps": sorted(set(local_gaps)),
            }
            entry["reachable_assumptions"], entry["incomplete_through"] = assumption_paths(entry, by_id)
            features = set()
            for edge in entry["direct_edges"]:
                target = by_id[edge["target"]]
                features.update(target["extensions"])
                features.update(target["extensions_through_edges"])
            entry["extensions_through_edges"] = sorted(features)
            by_id[identity] = entry
            visible[name].append(identity)
            if kind in {"assumption", "section_variable"}:
                sections[-1][1].append(identity)

    finish_module(path)
    return list(by_id.values())


def check_order(rzk, root, modules, entries):
    trace = {"status": "omitted", "dependency_trace": "unavailable"}
    if rzk is None:
        return trace
    version = subprocess.check_output([str(rzk.resolve()), "version"], text=True, timeout=10).strip()
    trace["version"] = version
    if version != "0.11.4":
        return {**trace, "status": "unexpected_version"}
    original_config = git(root, "show", "HEAD:rzk.yaml")
    if (root / "rzk.yaml").read_text() != original_config or any(
        not (root / m["path"]).is_file() or (root / m["path"]).read_text() != m["text"] for m in modules
    ):
        return {**trace, "status": "working_tree_differs"}
    result = subprocess.run([str(rzk.resolve()), "typecheck", "--rstt-safe=off", "--json"],
                            cwd=root, capture_output=True, text=True, timeout=180, check=False)
    loaded = []
    checked = Counter()
    module = None
    for line in result.stderr.splitlines():
        if line.startswith("Loading file "):
            loaded.append(line.removeprefix("Loading file "))
        if line.startswith("Checking module from "):
            module = line.removeprefix("Checking module from ")
        if match := CHECKED.match(line):
            checked.update((module, match[1], name) for name in match[2].split())

    normalized = {"definition": "define", "datatype": "data", "postulate": "postulate",
                  "assumption": "assume", "section_variable": "assume"}
    expected = Counter((entry["source"]["path"], normalized[entry["kind"]], entry["name"]) for entry in entries)
    return {**trace, "status": "ok" if result.returncode == 0 else "typecheck_failed", "exit": result.returncode,
            "module_order_matches": loaded == [module["path"] for module in modules], "loaded_modules": len(loaded),
            "checked_names": sum(checked.values()), "declaration_names_match": checked == expected,
            "unscanned_names": sorted((checked - expected).elements()),
            "unconfirmed_names": sorted((expected - checked).elements())}


def compare_hub_inventory(modules, entries, repository):
    # Use the Hub's raw Markdown regex on the project's included files at the pin.
    # The Hub scans more files, with vendored inputs and datatypes excluded.
    raw = Counter((m["path"], name) for m in modules if m["repository"] == repository
                  for name in HUB_DECL.findall(m["text"]))
    scan_names = Counter((e["source"]["path"], e["name"]) for e in entries
                         if e["source"]["repository"] == repository and e["kind"] in {"definition", "postulate"})
    return {"raw_markdown_count_in_own_includes": sum(raw.values()),
            "scanned_count_in_own_includes": sum(scan_names.values()),
            "only_raw": sorted((raw - scan_names).elements()), "only_scan": sorted((scan_names - raw).elements())}


def corpus(root, repository, revision, dependencies, rzk):
    modules, gaps = expanded_modules(root, repository, revision, dependencies)
    entries = scan(modules, gaps)
    trace = check_order(rzk, root, modules, entries)
    if trace.get("module_order_matches") is False:
        gaps.append({"kind": "compiler_module_order_mismatch"})
    if trace.get("declaration_names_match") is False:
        gaps.append({"kind": "compiler_declaration_name_mismatch"})
    if trace["status"] not in {"ok", "omitted"}:
        gaps.append({"kind": "compiler_" + trace["status"]})
    return {
        "schema_version": 1, "revision": revision, "coverage": "partial", "gaps": gaps, "compiler": trace,
        "modules": [{k: v for k, v in module.items() if k != "text"} for module in modules],
        "counts": dict(Counter(entry["kind"] for entry in entries)),
        "hub_inventory_crosscheck": compare_hub_inventory(modules, entries, repository),
        "declarations": entries,
    }


def compact_references(entries):
    positions = {entry["id"]: index for index, entry in enumerate(entries)}
    for entry in entries:
        entry["direct_edges"] = [{**edge, "target": positions[edge["target"]]} for edge in entry["direct_edges"]]
        for assumption in entry["reachable_assumptions"]:
            assumption["id"] = positions[assumption["id"]]
            assumption["path"] = [positions[step] for step in assumption["path"]]
        entry["incomplete_through"] = [positions[step] for step in entry["incomplete_through"]]


def inspect_entries(entries, name):
    for entry in entries:
        if name not in (entry["name"], entry["id"]):
            continue
        yield {
            **entry,
            "direct_edges": [{**edge, "target": entries[edge["target"]]["id"]} for edge in entry["direct_edges"]],
            "reachable_assumptions": [
                {**a, "id": entries[a["id"]]["id"], "path": [entries[step]["id"] for step in a["path"]]}
                for a in entry["reachable_assumptions"]
            ],
            "incomplete_through": [entries[step]["id"] for step in entry["incomplete_through"]],
        }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    scan_parser = commands.add_parser("scan")
    scan_parser.add_argument("--formalizations", required=True, type=Path)
    scan_parser.add_argument("--shott", required=True, type=Path)
    scan_parser.add_argument("--rzk", type=Path, help="use Rzk v0.11.4 to cross-check module order and source typechecking")
    scan_parser.add_argument("--output", required=True, type=Path)
    inspect_parser = commands.add_parser("inspect")
    inspect_parser.add_argument("report", type=Path)
    inspect_parser.add_argument("corpus", choices=("formalizations", "shott"))
    inspect_parser.add_argument("name", help="declaration name or qualified ID")
    args = parser.parse_args()
    if args.command == "inspect":
        data = json.loads(args.report.read_text())[args.corpus]
        rows = list(inspect_entries(data["declarations"], args.name))
        print(json.dumps({"revision": data["revision"], "coverage": data["coverage"],
                          "gaps": data["gaps"], "compiler": data["compiler"],
                          "matches": rows}, ensure_ascii=False, indent=2))
        return 0 if rows else 1

    try:
        data = {
            "formalizations": corpus(args.formalizations, "higher-category-formalization/rzk-formalizations",
                                    FORMALIZATIONS, {"dependencies/sHoTT": ("rzk-lang/sHoTT", UPSTREAM_SHOTT)}, args.rzk),
            "shott": corpus(args.shott, "higher-category-formalization/rzk-shott", ORG_SHOTT, {}, args.rzk),
        }
    except (OSError, ValueError, yaml.YAMLError, subprocess.SubprocessError) as error:
        parser.error(str(error))
    for result in data.values():
        compact_references(result["declarations"])
    with args.output.open("w", encoding="utf-8") as output:
        json.dump(data, output, ensure_ascii=False, separators=(",", ":"))
        output.write("\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
