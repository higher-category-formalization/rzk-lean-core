"""Offline checks. Run check_profile.py after the build for actual BNFC and Lean lookups."""
import json
import unittest

from check_profile import PROFILE, grammar_map, lean_input, validate
from run import SUITE, manifest_cases


class ProfileTest(unittest.TestCase):
    def setUp(self):
        self.profile = json.loads(PROFILE.read_text(encoding="utf-8"))
        self.manifest = json.loads((SUITE / "manifest.json").read_text())
        self.rows = self.profile["rows"]

    def test_crosswalk_and_registrations(self):
        validate(self.profile, self.manifest)
        lean_input(self.profile)

    def test_duplicated_row_in_place_of_missing(self):
        self.rows[0] = self.rows[1]
        with self.assertRaisesRegex(ValueError, "surface rows"):
            validate(self.profile, self.manifest)

    def test_duplicate_production(self):
        self.profile["options"]["productions"] += " Var"
        with self.assertRaisesRegex(ValueError, "duplicate production"):
            validate(self.profile, self.manifest)

    def test_new_spelling_instead_of_primary(self):
        self.rows[0]["productions"] = self.rows[0]["productions"].replace("Cube2 ", "ASCII_Cube2 ")
        with self.assertRaisesRegex(ValueError, "primary grammar"):
            validate(self.profile, self.manifest)

    def test_changed_pin(self):
        self.manifest["baselines"]["postfix"]["revision"] = "other"
        with self.assertRaisesRegex(ValueError, "postfix pin"):
            validate(self.profile, self.manifest)

    def test_wrong_safety_mode(self):
        self.profile["options"]["rzk"]["mode"] = "off"
        with self.assertRaisesRegex(ValueError, "hurkens"):
            validate(self.profile, self.manifest)

    def test_missing_lean_control(self):
        self.rows[0]["lean"] = "not-registered"
        with self.assertRaisesRegex(ValueError, "bounded Lean"):
            validate(self.profile, self.manifest)

    def test_aliases_and_drift(self):
        text = ('Sharp. Modality ::= "♯" ;\nASCII_Sharp. Modality ::= "_#" ;\n'
                'other. Modality ::= "other" ;\ndefine other = Sharp ;\n')
        owners = {"Sharp": "modal"}
        self.assertEqual(grammar_map(text, owners),
                         {"Sharp": "modal", "ASCII_Sharp": "modal", "other": "modal"})
        for bad in (text + text, text + 'New. Term ::= "x" ;\n',
                    text.replace("= Sharp ;", "= Missing ;"), text + "define other = Sharp ;\n"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                grammar_map(bad, owners)

    def test_profile_counterexamples(self):
        cases = {(c["checker"], c["mode"], c["id"]): c for c in manifest_cases(self.manifest)}
        checks = [
            ("release", "error", "hurkens", "legal-schema", "TypeErrorRSTT", 31, 1,
             "expected an object type", "diagonal-and-identity-endpoint"),
            ("postfix", "off", "ill-variance-all-equal", "happy-variance-conversion",
             "TypeErrorUnifyTerms", 6, 6, "A [⊤ ↦ a]", "diagonal-and-identity-endpoint"),
            ("postfix", "off", "ill-match-modal-recursive", "happy-match-modal",
             "TypeErrorOther", 8, 6, "recursive inductive types", "modal-match-replay"),
            ("postfix", "off", "ill-modal-sharp-disjunction-coverage", "happy-modal-tope-disjunctions",
             "TypeErrorTopeNotSatisfied", 6, 13, "♯ (i ≡ 0ᵢ) ∨ ♯ (i ≡ 1ᵢ)", "modal-disjunction-replay"),
        ]
        for pin, mode, bad, good, code, line, column, fragment, replay in checks:
            with self.subTest(case=bad):
                expected = cases[pin, mode, bad]["expected"]
                self.assertEqual((expected["outcome"], expected["code"], expected["line"],
                                  expected["column"]), ("reject", code, line, column))
                self.assertIn(fragment, expected["contains"])
                self.assertEqual(cases[pin, mode, good]["expected"]["outcome"], "accept")
                self.assertEqual(cases["lean", "bounded", replay]["expected"]["outcome"], "accept")
