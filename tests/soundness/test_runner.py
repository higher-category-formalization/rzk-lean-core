import json
from subprocess import CompletedProcess
import unittest

from run import lean_result, matches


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
