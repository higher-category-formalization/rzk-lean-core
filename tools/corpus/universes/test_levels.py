"""Checks on the diagnostic level solver and coverage reporting."""

import unittest

from tools.corpus.universes.audit import coverage
from tools.corpus.universes.levels import Batch, ZERO, lean_batch, maximum, succ


class UniverseAuditTests(unittest.TestCase):
    def test_uses_maximum_and_all_formation_levels(self):
        batch = Batch()
        small = batch.fresh("small")
        large = batch.fresh("large")
        batch.add(small, "eq", succ(ZERO), "", {})
        batch.add(maximum(succ(small), ZERO), "le", large, "", {})
        batch.inventory(succ(large))
        candidate = batch.candidate(4)
        self.assertEqual(candidate["values"], {"small": 1, "large": 2})
        self.assertEqual(candidate["height"], 4)
        self.assertIn("(.max (.succ (.var 0)) .zero)", lean_batch("test", batch.record(4)))

    def test_fresh_instances_can_take_different_levels(self):
        batch = Batch()
        first = batch.fresh("first")
        next_instance = batch.fresh("next")
        batch.add(first, "eq", ZERO, "", {})
        batch.add(succ(first), "le", next_instance, "", {})
        self.assertEqual(batch.candidate(1)["values"], {"first": 0, "next": 1})
        with self.assertRaises(ValueError):
            batch.fresh("first")

    def test_exhaustion_does_not_claim_conflict(self):
        batch = Batch()
        level = batch.fresh("level")
        batch.add(succ(succ(ZERO)), "le", level, "", {})
        self.assertEqual(batch.candidate(1)["status"], "no_valuation_within_bound")
        self.assertEqual(batch.candidate(2)["values"], {"level": 2})

    def test_coverage_keeps_skips_and_modal_obligations(self):
        source = {"declarations": [{"id": "A", "kind": "section_variable"},
                                   {"id": "B", "kind": "definition"},
                                   {"id": "C", "kind": "definition"}],
                  "coverage": "partial", "gaps": [{"kind": "missing_import"}]}
        cases = [{"target": "C", "candidate": {"status": "valuation_found"},
                  "unresolved": [], "unresolved_modal": ["need flat"]}]
        result = coverage(source, cases)
        self.assertEqual(result["counts"], {"skipped_hypotheses": 1, "skipped": 2, "unsupported_forms": 1, "unresolved": 1})
        self.assertEqual(result["dependency_gaps"], source["gaps"])
        self.assertEqual([row["id"] for row in result["skipped"]], ["A", "B"])


if __name__ == "__main__":
    unittest.main()
