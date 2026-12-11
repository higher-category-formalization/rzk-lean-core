"""End-to-end parser and Lean driver controls. Set RZK_PARSER to the pinned helper."""

import copy
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import capture


def file(name, text):
    return dict(repository="fixture", revision="v1", source_path=name, path=name, text=text)


PRELUDE = file("A.rzk", "#lang rzk-1\n#postulate x : U\n")
CLIENT = file("B.rzk.md", r"""Literate fixture.
```text
#def ignored : U := ?hole
```
```rzk
#lang rzk-1
#section Demo
#set-option "verbosity" = "normal"
#variable P : U
#def local uses (P) (x : P) : P := x
#end Demo
#def ascii (A : U) : A -> A := \ z -> z
#def unicode (A : U) : A → A := \ z → z
#data Bit := bzero | bone
#def imported (p : x) : x := p
```
""")


def fixture(client=CLIENT):
    modules = capture.parse(Path(os.environ["RZK_PARSER"]), [PRELUDE, client])
    return dict(manifest=dict(owner="fixture", revision="v1", digest="fixture",
                              parser="fbd8b2676c1aeabdad4ec3fc4df8b0948218584a",
                              flags=["rzk-1", "--rstt-safe=off", "holes=forbidden"],
                              order=[m["key"] for m in modules]), modules=modules)


class DriverTests(unittest.TestCase):
    def check(self, trusted, candidate=None, error=None):
        with tempfile.TemporaryDirectory() as folder:
            args = ["lake", "env", "lean", "-DwarningAsError=true", "--run",
                    "tools/source-files/Driver.lean"]
            for name, data in [("trusted", trusted), ("candidate", candidate)]:
                if data is not None:
                    path = Path(folder) / name
                    path.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
                    args.append(path)
            result = subprocess.run(args, text=True, capture_output=True)
            log = result.stdout + result.stderr
            if error is None:
                self.assertEqual(result.returncode, 0, log)
                self.assertIn("modules=2 entries=14 last=imported", log)
            else:
                self.assertNotEqual(result.returncode, 0, log)
                self.assertIn(error, log)

    def test_order_scope_and_surface(self):
        source = fixture()
        events = source["modules"][1]["events"]
        self.assertEqual(len(events), 9)
        self.assertEqual(events[3]["line"], 10)
        self.assertEqual(events[3]["locals"], ["x"])
        self.assertEqual(events[3]["uses"], ["P"])
        self.assertIn("->", events[5]["canonical"])
        self.assertIn("→", events[6]["canonical"])
        self.assertIn("ind-op-Bit", events[7]["generated"])
        self.assertEqual(events[8]["header"], ["x"])
        self.assertEqual(events[8]["body"], ["p"])
        self.check(source, source)

    def test_bad_prefix(self):
        source = fixture()
        # Copy separately because the Python producer shares immutable keys.
        source["modules"][1]["imports"] = [dict(source["modules"][0]["key"], digest="stale")]
        self.check(source, error="rejected source environment")

    def test_wrong_option_and_origin(self):
        original = fixture()
        changed = fixture(dict(CLIENT, text=CLIENT["text"].replace('"normal"', '"silent"')))
        self.check(changed)
        self.check(original, changed, "capture mismatch")
        swapped = copy.deepcopy(original)
        swapped["modules"][1]["events"][7]["generated"][0] = "other"
        self.check(original, swapped, "capture mismatch")

    def test_nested_section_and_top_level_freshness(self):
        source = CLIENT["text"]
        nested = source.replace("#variable P : U", "#section Inner\n#variable P : U\n#end Inner")
        self.check(fixture(dict(CLIENT, text=nested)))
        for text in [
            source.replace("#variable P", "#variable x : U\n#variable P"),
            source.replace("#variable P", "#variable P : U\n#variable P"),
            source.replace("#def local", "#def P"),
            source.replace("#data Bit", "#variable ind-Bit : U\n#data Bit"),
        ]:
            self.check(fixture(dict(CLIENT, text=text)), error="rejected source environment")

    def test_hole_and_scope_escape(self):
        for text in [CLIENT["text"].replace(":= p\n```", ":= ?missing\n```"),
                     CLIENT["text"].replace("imported (p", "imported uses (P) (p")]:
            self.check(fixture(dict(CLIENT, text=text)), error="rejected source environment")


if __name__ == "__main__":
    unittest.main()
