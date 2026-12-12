#!/usr/bin/env python3
"""Run the pinned upstream and Lean soundness regressions and emit JSON evidence."""

import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile


SUITE = Path(__file__).resolve().parent
REPO = SUITE.parents[1]
CHECKERS = ("release", "postfix", "lean")


def run(command, cwd=REPO):
    return subprocess.run(command, cwd=cwd, capture_output=True, check=False, timeout=120)


def output(result):
    return (result.stdout + result.stderr).decode("utf-8", errors="replace")


def git(root, *arguments):
    result = run(["git", "-C", str(root), *arguments])
    if result.returncode:
        raise ValueError(output(result).strip())
    return result.stdout


def digest(data):
    return hashlib.sha256(data).hexdigest()


def setup_checker(name, pinned, args):
    if name == "lean":
        lake = shutil.which("lake")
        if lake is None:
            raise ValueError("lake is unavailable")
        result = run([lake, "--wfail", "build"])
        if result.returncode:
            raise ValueError(output(result).strip())
        version_check = run([lake, "env", "lean", "--version"])
        version = output(version_check).strip()
        if version_check.returncode or not version.startswith(f"Lean (version {pinned['version']},"):
            raise ValueError(f"expected Lean {pinned['version']}: {version}")
        revision = git(REPO, "rev-parse", "HEAD").decode().strip()
        return [lake, "env", "lean", "-DwarningAsError=true"], {"version": version, "revision": revision,
                                     "toolchain": pinned["toolchain"]}

    root = getattr(args, f"{name}_tree")
    executable = getattr(args, f"{name}_rzk")
    if root is None or executable is None:
        raise ValueError(f"provide --{name}-tree and --{name}-rzk")
    revision = git(root, "rev-parse", "HEAD").decode().strip()
    if revision != pinned["revision"]:
        raise ValueError(f"expected source {pinned['revision']}, got {revision}")

    command = [str(executable.resolve())]
    if name == "postfix" and args.postfix_loader is not None:
        command = [str(args.postfix_loader.resolve()), "--library-path", args.postfix_library_path, *command]
    result = run([*command, "version"])
    version = result.stdout.decode().strip()
    if result.returncode or version != pinned["version"]:
        raise ValueError(f"expected rzk {pinned['version']}: {output(result).strip()}")

    binary_digest = digest(executable.read_bytes())
    return command, {
        "version": version,
        "revision": revision,
        "binary_sha256": binary_digest,
        "matches_reference_binary": binary_digest == pinned["reference_binary_sha256"],
    }


def json_lines(text):
    for line in text.splitlines():
        try:
            yield json.loads(line)
        except json.JSONDecodeError:
            pass


def rzk_result(plain, result):
    status = {"plain_exit": plain.returncode, "exit": result.returncode}
    if plain.returncode != result.returncode:
        return {**status, "outcome": "tool_error", "message": "plain and JSON exits differ"}

    try:
        records = json.loads(result.stdout)
    except ValueError:
        text = output(result)
        if result.returncode == 1 and ("An error occurred when parsing file" in text or "Layout error:" in text):
            return {**status, "outcome": "syntax_error", "message": text}
        return {**status, "outcome": "tool_error", "message": text}

    if not isinstance(records, list):
        return {**status, "outcome": "tool_error", "message": "expected a diagnostic array"}
    diagnostics = []
    for item in records:
        if (not isinstance(item, dict) or item.get("severity") not in ("warning", "error")
                or not isinstance(item.get("code"), str) or not isinstance(item.get("message"), str)
                or not isinstance(item.get("location"), (dict, type(None)))):
            return {**status, "outcome": "tool_error", "message": "invalid Rzk diagnostic"}
        location = item.get("location") or {}
        diagnostics.append({
            "code": item["code"], "severity": item["severity"], "message": item["message"],
            "line": location.get("line"), "column": location.get("column"),
        })

    first_error = next((d for d in diagnostics if d["severity"] == "error"), None)
    evidence = {**status, "diagnostics": diagnostics}
    if result.returncode == 0 and first_error is None:
        return {**evidence, "outcome": "accept"}
    if result.returncode == 1 and first_error is not None:
        return {**evidence, "outcome": "reject", **first_error}
    return {**evidence, "outcome": "tool_error", "message": output(result)}


def lean_result(result):
    text = output(result)
    diagnostics = [
        {"code": item["kind"], "severity": item["severity"],
         "line": (item.get("pos") or {}).get("line"), "message": item["data"]}
        for item in json_lines(text)
        if isinstance(item, dict) and {"kind", "severity", "data"} <= item.keys()
    ]
    first_error = next((d for d in diagnostics if d["severity"] == "error"), None)
    if result.returncode == 0 and first_error is None:
        return {"outcome": "accept", "exit": 0, "diagnostics": diagnostics}
    if result.returncode == 1 and first_error is not None:
        message = first_error["message"]
        outcome = "syntax_error" if message.startswith(("unexpected token", "unexpected end of input")) else "reject"
        return {"outcome": outcome, "exit": 1, "diagnostics": diagnostics, **first_error}
    return {"outcome": "tool_error", "exit": result.returncode, "message": text}


def source_for(case, args):
    source = case["source"]
    if "local" in source:
        return SUITE / source["local"], None

    root = getattr(args, f"{case['checker']}_tree")
    contents = git(root, "show", f"HEAD:{source['path']}")
    actual = digest(contents)
    if actual != source["sha256"]:
        raise ValueError(f"digest mismatch for {source['path']}")
    return Path(source["path"]).name, contents


def execute_case(case, command, args):
    source, contents = source_for(case, args)
    if case["checker"] == "lean":
        return lean_result(run([*command, "--json", str(source)]))

    with tempfile.TemporaryDirectory(prefix="rzk-soundness-") as scratch:
        if contents is not None:
            source = Path(scratch) / source
            source.write_bytes(contents)
        check = [*command, "typecheck", f"--rstt-safe={case['mode']}"]
        plain = run([*check, str(source)], scratch)
        result = run([*check, "--json", str(source)], scratch)
    return rzk_result(plain, result)


def manifest_cases(manifest):
    yield from manifest["cases"]
    for pair in manifest.get("paired_rzk", []):
        for name in ("release", "postfix"):
            expected = pair["expected"]
            if name == "postfix":
                expected = pair.get("postfix", expected)
            yield {
                "id": Path(pair["local"]).with_suffix("").relative_to("..").as_posix(),
                "checker": name, "mode": "off", "source": {"local": pair["local"]},
                "expected": expected, "issues": [705],
            }


def matches(expected, observed):
    return (
        observed["outcome"] == expected["outcome"]
        and ("code" not in expected or expected["code"] == observed.get("code"))
        and ("line" not in expected or expected["line"] == observed.get("line"))
        and ("column" not in expected or expected["column"] == observed.get("column"))
        and ("contains" not in expected or expected["contains"] in observed.get("message", ""))
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", type=Path, default=SUITE / "manifest.json")
    parser.add_argument("--checker", action="append", choices=CHECKERS, help="select a checker (repeatable)")
    for name in ("release", "postfix"):
        parser.add_argument(f"--{name}-tree", type=Path)
        parser.add_argument(f"--{name}-rzk", type=Path)
    parser.add_argument("--postfix-loader", type=Path, help="optional compatible Linux ELF loader")
    parser.add_argument("--postfix-library-path", help="library path for the optional loader")
    args = parser.parse_args()
    if bool(args.postfix_loader) != bool(args.postfix_library_path):
        parser.error("--postfix-loader and --postfix-library-path must be used together")

    manifest = json.loads(args.manifest.read_text())
    selected = tuple(dict.fromkeys(args.checker or CHECKERS))
    commands, baselines, blocked = {}, {}, {}
    for name in selected:
        try:
            commands[name], baselines[name] = setup_checker(name, manifest["baselines"][name], args)
        except (OSError, ValueError, subprocess.TimeoutExpired) as error:
            blocked[name] = str(error)

    results = []
    for case in manifest_cases(manifest):
        name = case["checker"]
        if name not in selected:
            continue
        expected = case["expected"]
        if expected["outcome"] == "pending":
            observed = {"outcome": "pending", "reason": case["reason"]}
        elif name in blocked:
            observed = {"outcome": "blocked", "reason": blocked[name]}
        else:
            try:
                observed = execute_case(case, commands[name], args)
            except (OSError, ValueError, subprocess.TimeoutExpired) as error:
                observed = {"outcome": "tool_error", "message": str(error)}
        results.append({
            "id": case["id"],
            "checker": name,
            "mode": case["mode"],
            "source": case.get("source"),
            "expected": expected,
            "observed": observed,
            "matches": matches(expected, observed),
            "issues": case["issues"],
        })

    print(json.dumps({"baselines": baselines, "blocked": blocked, "cases": results}, indent=2))
    if any(not row["matches"] and row["observed"]["outcome"] != "blocked" for row in results):
        return 1
    return 2 if blocked else 0


if __name__ == "__main__":
    raise SystemExit(main())
