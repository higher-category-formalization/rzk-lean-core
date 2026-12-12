import json
from subprocess import CompletedProcess
import unittest

from run import SUITE, lean_result, manifest_cases, matches, rzk_result


def error(line, message, kind="[anonymous]"):
    return {"kind": kind, "severity": "error", "pos": {"line": line}, "data": message}


def report(*messages):
    stdout = "\n".join(json.dumps(message) for message in messages).encode()
    return lean_result(CompletedProcess(["lean"], 1, stdout, b""))


class FirstDiagnosticTest(unittest.TestCase):
    def test_tagged_error_before_intended_check(self):
        expected = {"outcome": "reject", "line": 2, "contains": "Type mismatch"}
        observed = report(error(1, "Unknown identifier", "lean.unknownIdentifier"), error(2, "Type mismatch"))
        self.assertFalse(matches(expected, observed))
        self.assertEqual(observed["code"], "lean.unknownIdentifier")

    def test_message_fragment_from_later_error_does_not_match(self):
        observed = report(error(1, "Type mismatch"), error(3, "Type mismatch at laterBadValue"))
        self.assertFalse(matches({"outcome": "reject", "line": 1, "contains": "laterBadValue"}, observed))
        self.assertTrue(matches({"outcome": "reject", "line": 1, "contains": "Type mismatch"}, observed))


def rzk_report(plain_exit, json_exit, stdout):
    return rzk_result(CompletedProcess(["rzk"], plain_exit, b"", b""),
                      CompletedProcess(["rzk", "--json"], json_exit, stdout, b""))


class RzkDiagnosticTest(unittest.TestCase):
    failure = {"code": "TypeErrorUnifyTerms", "message": "different values", "severity": "error",
               "location": {"line": 5, "column": 40}}
    warning = {"code": "RSTTSchematicWarning", "message": "schema", "severity": "warning"}

    def test_mismatched_status(self):
        for plain, machine, data in [(1, 0, []), (0, 1, [self.failure]), (2, 1, [self.failure])]:
            observed = rzk_report(plain, machine, json.dumps(data).encode())
            self.assertEqual(observed["outcome"], "tool_error")
            self.assertEqual((observed["plain_exit"], observed["exit"]), (plain, machine))

    def test_missing_or_malformed_json(self):
        for data in (b"", b"garbage", b"[]\n[]", b"{}", b"[null]", b'[{"code":"invalid"}]'):
            with self.subTest(data=data):
                self.assertEqual(rzk_report(0, 0, data)["outcome"], "tool_error")

    def test_inconsistent_status_and_diagnostics(self):
        for code, data in [(0, [self.failure]), (1, []), (1, [self.warning]), (2, [self.failure])]:
            self.assertEqual(rzk_report(code, code, json.dumps(data).encode())["outcome"], "tool_error")

    def test_first_error_after_warning(self):
        self.assertEqual(rzk_report(0, 0, json.dumps([self.warning]).encode())["outcome"], "accept")
        first = {**self.failure, "location": {"line": 5, "column": 34}, "message": "earlier"}
        observed = rzk_report(1, 1, json.dumps([self.warning, first, self.failure]).encode())
        expected = {"outcome": "reject", "code": first["code"], "line": 5, "column": 34}
        self.assertTrue(matches(expected, observed))
        self.assertFalse(matches({**expected, "column": 40}, observed))
        self.assertFalse(matches({**expected, "contains": "different values"}, observed))


class ManifestTest(unittest.TestCase):
    def test_registered_controls(self):
        cases = list(manifest_cases(json.loads((SUITE / "manifest.json").read_text())))
        keys = [(row["id"], row["checker"], row["mode"]) for row in cases]
        self.assertEqual(len(keys), len(set(keys)))
        local = [(row["source"]["local"], row["checker"], row["mode"])
                 for row in cases if "local" in row.get("source", {})]
        self.assertEqual(len(local), len(set(local)))
        for source, _, _ in local:
            self.assertTrue((SUITE / source).is_file(), source)
        for path in (SUITE.parent / "full-verify").glob("*.lean"):
            self.assertIn(("../full-verify/" + path.name, "lean", "bounded"), local)
        for directory in ("conversion", "recor", "restriction", "shape", "patterns", "realization"):
            for path in (SUITE.parent / directory).glob("*.rzk"):
                for name in ("release", "postfix"):
                    self.assertIn((f"../{directory}/{path.name}", name, "off"), local)

    def test_pin_specific_outcome(self):
        release = {"outcome": "reject", "line": 5}
        postfix = {"outcome": "accept"}
        pair = {"local": "../shape/compare-diagonal.rzk", "expected": release, "postfix": postfix}
        cases = manifest_cases({"cases": [], "paired_rzk": [pair]})
        self.assertEqual([(x["checker"], x["expected"]) for x in cases],
                         [("release", release), ("postfix", postfix)])
