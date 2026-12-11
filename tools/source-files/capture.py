"""Trusted adapter from the pinned Git trees and Rzk parser to SourceFiles.Input."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "corpus" / "dependencies"))
import report  # noqa: E402


def digest(text):
    return sha256(text.encode("utf-8")).hexdigest()


def parse(parser, sources):
    """Feed immutable git-show contents to the parser, never a mutable checkout."""
    with TemporaryDirectory() as folder:
        paths = []
        for i, source in enumerate(sources):
            path = Path(folder) / f"{i}.rzk.md"
            path.write_bytes(source["text"].encode("utf-8"))
            paths.append(path)
        raw = subprocess.check_output([parser, *paths])
    modules = []
    imports = []
    for source, line in zip(sources, raw.split(b"\n")[:-1], strict=True):
        data = json.loads(line)
        code = data["code"]
        events = data["events"]
        end = (len(code.split("\n")) + 1, 1)
        for event in reversed(events):
            event["endLine"], event["endColumn"] = end
            end = (event["line"], event["column"])
        key = dict(owner=source["repository"], revision=source["revision"],
                   path=source["source_path"], mounted=source["path"],
                   digest=digest(source["text"]), codeDigest=digest(code))
        modules.append(dict(key=key, imports=imports.copy(), events=events))
        imports.append(key)
    return modules


def capture(root, parser, project):
    if project == "formalizations":
        owner, revision = "higher-category-formalization/rzk-formalizations", report.FORMALIZATIONS
        deps = {"dependencies/sHoTT": ("rzk-lang/sHoTT", report.UPSTREAM_SHOTT)}
        if report.git(root, "rev-parse", f"{revision}:dependencies/sHoTT").strip() != report.UPSTREAM_SHOTT:
            raise ValueError("wrong vendored sHoTT gitlink")
    else:
        owner, revision = "higher-category-formalization/rzk-shott", report.ORG_SHOTT
        deps = {}
    sources, gaps = report.expanded_modules(root, owner, revision, deps)
    if gaps or not sources:
        raise ValueError(f"incomplete ordered closure: {gaps}")
    modules = parse(parser, sources)
    return dict(manifest=dict(owner=owner, revision=revision,
                              digest=digest(report.git(root, "show", f"{revision}:rzk.yaml")),
                              parser="fbd8b2676c1aeabdad4ec3fc4df8b0948218584a",
                              flags=["rzk-1", "--rstt-safe=off", "holes=forbidden"],
                              order=[m["key"] for m in modules]), modules=modules)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("project", choices=["formalizations", "shott"])
    cli.add_argument("root", type=Path)
    cli.add_argument("parser", type=Path)
    cli.add_argument("output", type=Path)
    args = cli.parse_args()
    result = capture(args.root, args.parser.resolve(), args.project)
    args.output.write_text(json.dumps(result, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
