#!/usr/bin/env python3
"""Audit #682 row assignments and #665 registrations without replaying the tests.

After building Core, run
  lake env python3 -B tests/soundness/check_profile.py --release-tree DIR --postfix-tree DIR
Optionally pass --crosswalk FILE containing the Markdown issue comment.
Use --list to see all spellings, including aliases, under their primary rows.
The guard checks registration and Lean declaration kinds, not the adequacy of
the controls, elaboration, or the mathematical claims in the inventory.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess

from run import SUITE, digest, git, manifest_cases

PROFILE = SUITE / "profile.json"
PINS = {"release": "fbd8b2676c1aeabdad4ec3fc4df8b0948218584a",
        "postfix": "575d5954fec92e539f05511b2c7c1c9c3bc1ddf1"}
# #682, "Rules, fixtures and remaining obligations", first column in order.
ROWS = "7068b350302830dd7200185959c970b01c490b0b690e658941bff0571bd87485"
# Both git blobs are identical. Also pin the sorted primary labels offline.
GRAMMAR = "de3f54c4fb01da0ec90532ba91a7bcc1163cd24e35e7c967296b344702187b3c"
PRIMARY = "931a1cdbb0d2d3f393e50a9d7f4796bea717e67703ba6de201447dcde0db6fe2"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def fingerprint(lines):
    return digest(("\n".join(lines) + "\n").encode())


def surfaces(markdown):
    table = markdown.split("### Rules, fixtures and remaining obligations", 1)[1]
    lines = table.strip().split("\n\n", 1)[0].splitlines()
    return [line.split("|")[1].strip() for line in lines[2:]]


def grammar_map(text, owners):
    """Scope the extraction to the pinned, one-production-per-line BNFC file."""
    labels = re.findall(r"^(\w+)\.\s*\w+\s*::=", text, re.M)
    require(len(labels) == text.count("::=") == len(set(labels)), "duplicate or unparsed production")
    # BNFC define clauses desugar to the first constructor on the RHS.
    # Uppercase ASCII_ labels have no define clause and mirror the suffix.
    aliases = {label: label[6:] for label in labels if label.startswith("ASCII_")}
    for alias, target in re.findall(r"^define (\w+) [^\n=]*= (\w+)", text, re.M):
        require(alias not in aliases, f"duplicate alias {alias}")
        aliases[alias] = target
    require(aliases.keys() <= set(labels), "undefined alias")
    changed = (set(labels) - aliases.keys()) ^ owners.keys()
    require(not changed, f"unmapped or obsolete productions {sorted(changed)}")
    result = owners.copy()
    for alias, target in aliases.items():
        require(target in owners, f"unknown or indirect alias {alias} -> {target}")
        result[alias] = owners[target]
    return result


def validate(profile, manifest):
    rows = profile["rows"]
    require(fingerprint([r["surface"] for r in rows]) == ROWS, "changed #682 surface rows")
    require(profile["source"].strip(), "missing source boundary")
    for pin, revision in PINS.items():
        require(manifest["baselines"][pin]["revision"] == revision, f"changed {pin} pin")

    cases = {}
    for case in manifest_cases(manifest):
        key = case["checker"], case["mode"], case["id"]
        require(key not in cases, f"duplicate control {key}")
        cases[key] = case["expected"]["outcome"]

    owners = {}
    for row in [*rows, profile["options"]]:
        name = row.get("surface", "Inputs and options")
        for field in ("productions", "resolved", "gap", "model"):
            require(row[field].strip(), f"{name} missing {field}")
        for label in row["productions"].split():
            require(label not in owners, f"duplicate production {label}")
            owners[label] = name
        pair = row["rzk"]
        require(pair["pin"] in PINS, f"{name} needs Rzk controls")
        for outcome in ("accept", "reject"):
            key = pair["pin"], pair["mode"], pair[outcome]
            require(cases.get(key) == outcome, f"{name} requires {key} to {outcome}")
        if row is not profile["options"]:
            require(cases.get(("lean", "bounded", row["lean"])) == "accept",
                    f"{name} missing bounded Lean suite {row['lean']}")
    require(fingerprint(sorted(owners)) == PRIMARY, "changed primary grammar labels")
    return owners


def lean_input(profile):
    """Look up exact names in the built environment. No grep or proof placeholders."""
    lines = ["import RzkCore", "import Lean", "open Lean", "run_cmd do", "  let env ← getEnv"]
    for row in [*profile["rows"], profile["options"]]:
        for field, kind in (("theorem", "thmInfo"), ("rule", "ctorInfo")):
            if row is profile["options"] and field == "rule":
                continue  # Diagnostics have no kernel constructor.
            name = row[field]
            require(re.fullmatch(r"\w+(?:\.\w+)*", name), f"invalid {field} name {name}")
            lines.append(f'  unless (env.find? ``RzkCore.{name}).any (· matches .{kind} _) do '
                         f'throwError "expected {field} RzkCore.{name}"')
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for pin in PINS:
        parser.add_argument(f"--{pin}-tree", required=True, type=Path)
    parser.add_argument("--crosswalk", type=Path)
    parser.add_argument("--list", action="store_true")
    args = parser.parse_args()
    profile = json.loads(PROFILE.read_text(encoding="utf-8"))
    owners = validate(profile, json.loads((SUITE / "manifest.json").read_text()))
    if args.crosswalk:
        require(surfaces(args.crosswalk.read_text(encoding="utf-8")) ==
                [r["surface"] for r in profile["rows"]], "different #682 table")
    for pin, revision in PINS.items():
        tree = getattr(args, pin + "_tree")
        require(git(tree, "rev-parse", "HEAD").decode().strip() == revision, f"wrong {pin} tree")
        blob = git(tree, "show", f"{revision}:rzk/grammar/Syntax.cf")
        require(digest(blob) == GRAMMAR, f"changed {pin} grammar")
        mapped = grammar_map(blob.decode(), owners)
    subprocess.run(["lean", "--stdin"], text=True, input=lean_input(profile), check=True)
    print(f"{len(profile['rows'])} profile rows plus options, {len(owners)} primary productions, "
          f"{len(mapped) - len(owners)} aliases. Checked both pins, registrations and Lean anchors.")
    if args.list:
        for name in dict.fromkeys(owners.values()):
            print(name, " ".join(sorted(k for k, v in mapped.items() if v == name)), sep="\n  ")


if __name__ == "__main__":
    main()
