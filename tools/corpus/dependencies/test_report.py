"""Regression cases for the diagnostic graph and its retained uncertainty."""

from pathlib import Path
import subprocess
import tempfile
import unittest

import report


def module(path, text, repository="test/first"):
    return {"path": path, "source_path": path, "text": text, "repository": repository, "revision": "test-pin"}


class DependencyReportTests(unittest.TestCase):
    def test_indirect_postulate_and_unused_postulate(self):
        modules = [module("first.rzk", """#lang rzk-1
#postulate hidden : U
#postulate unused : U
#def inner : U := hidden
"""), module("second.rzk", """#lang rzk-1
#def outer : U := inner
""")]
        gaps = []
        indexed = {row["name"]: row for row in report.scan(modules, gaps)}
        outer = indexed["outer"]
        self.assertEqual(gaps, [])
        self.assertEqual(outer["direct_edges"][0]["target"], indexed["inner"]["id"])
        self.assertEqual(outer["reachable_assumptions"], [{
            "id": indexed["hidden"]["id"], "name": "hidden", "kind": "postulate", "certainty": "possible",
            "path": [outer["id"], indexed["inner"]["id"], indexed["hidden"]["id"]],
        }])
        self.assertEqual(outer["incomplete_through"], [indexed["inner"]["id"]])

    def test_section_and_module_assumptions_close_and_uses_have_locations(self):
        modules = [module("first.rzk", """#lang rzk-1
#assume a : U
#section part
#variable b : U
#def inside uses (a b) : U := b
#end part
"""), module("second.rzk", """#lang rzk-1
#def outer : U := inside
#def missing : U := b
""")]
        indexed = {row["name"]: row for row in report.scan(modules, [])}
        self.assertEqual(indexed["a"]["parameter_scope"], "module")
        self.assertEqual(indexed["b"]["parameter_scope"], "section")
        self.assertEqual(indexed["inside"]["section_path"], ["part"])
        self.assertEqual(indexed["inside"]["direct_edges"][1]["site"]["start"], {"line": 5, "column": 21})
        self.assertEqual([a["certainty"] for a in indexed["inside"]["reachable_assumptions"]], ["observed", "observed"])
        self.assertEqual([a["certainty"] for a in indexed["outer"]["reachable_assumptions"]], ["possible", "possible"])
        self.assertEqual(indexed["missing"]["direct_edges"], [])
        self.assertIn("name_not_visible_in_scan:b", indexed["missing"]["coverage_gaps"])

    def test_same_name_in_two_corpora_gets_distinct_source_ids(self):
        text = "#def shared : U := U"
        first, = report.scan([module("a.rzk", text)], [])
        second, = report.scan([module("a.rzk", text, "test/second")], [])
        self.assertEqual(first["name"], second["name"])
        self.assertNotEqual(first["id"], second["id"])

    def test_conversion_only_dependency_retains_coverage_gap(self):
        source = (Path(__file__).parent / "fixtures" / "conversion.rzk").read_text()
        indexed = {row["name"]: row for row in report.scan([module("fixture.rzk", source)], [])}
        converted = indexed["by-conversion"]
        self.assertEqual([edge["target"] for edge in converted["direct_edges"]],
                         [indexed[name]["id"] for name in ("nat", "given")])
        self.assertEqual(converted["reachable_assumptions"][0]["path"],
                         [indexed[name]["id"] for name in ("by-conversion", "given", "alias", "hidden")])
        self.assertIn("implicit_elaboration_and_conversion_dependencies_unavailable", converted["coverage_gaps"])

    def test_compact_references_round_trip(self):
        modules = [module("fixture.rzk", "#postulate hidden : U\n#assume A B : hidden\n#def proof : U := hidden")]
        entries = report.scan(modules, [])
        expected, = [entry for entry in entries if entry["name"] == "proof"]
        report.compact_references(entries)
        decoded, = report.inspect_entries(entries, "proof")
        self.assertEqual(decoded["direct_edges"][0]["target"], entries[0]["id"])
        self.assertEqual(decoded["reachable_assumptions"][0]["path"], [expected["id"], entries[0]["id"]])
        self.assertEqual(list(report.inspect_entries(entries, expected["id"])), [decoded])
        second_assumption, = report.inspect_entries(entries, "B")
        self.assertEqual(second_assumption["direct_edges"][0]["target"], entries[0]["id"])

    def test_missing_import_and_pinned_own_file_are_reported(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            subprocess.run(["git", "init", "-q", folder], check=True)
            (root / "rzk.yaml").write_text("include:\n  - dependencies/**/imports/*.rzk.md\n  - src/**/*.rzk.md\n")
            (root / "src").mkdir()
            source = root / "src" / "main.rzk.md"
            source.write_text("```rzk\n#def proof : U := unknown\n```\n")
            report.git(root, "add", ".")
            report.git(root, "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                       "commit", "-m", "pinned source")
            pin = report.git(root, "rev-parse", "HEAD").strip()
            (root / "dependencies").mkdir()
            source.write_text("uncommitted text")
            result = report.corpus(root, "test/repo", pin, {"dependencies": ("test/dep", "missing")}, None)
            self.assertEqual(result["coverage"], "partial")
            self.assertEqual([gap["kind"] for gap in result["gaps"]], ["missing_or_wrong_import", "empty_include"])
            entry, = result["declarations"]
            self.assertEqual(entry["name"], "proof")
            self.assertEqual(entry["reachable_assumptions"], [])
            self.assertTrue(entry["coverage_gaps"])

    def test_rzk_markdown_and_spans(self):
        text = """```text
#def prose : U := U
```
``` { .rzk title="example" }
{- #def ignored : U := U -}
#def α→A (A : U) : U := A
```
"""
        entry, = report.scan([module("a.rzk.md", text)], [])
        self.assertEqual(entry["name"], "α→A")
        self.assertEqual(entry["span"]["start"], {"line": 6, "column": 1})
        self.assertEqual(entry["parameters"], [{"names": ["A"], "annotation": "U", "schematic_syntax": True}])


if __name__ == "__main__":
    unittest.main()
