"""Extract an auditable universe-constraint fragment from the pinned Rzk corpora."""

import argparse
from collections import Counter
import json
from pathlib import Path
import re

from tools.corpus.dependencies import report
from tools.corpus.universes.levels import Batch, ZERO, lean_batch, maximum, succ


PINS = {"formalizations": report.FORMALIZATIONS, "shott": report.ORG_SHOTT}
MARKING_FILE = "src/categories/34-descent-of-classifying-maps.rzk.md"
DIRECTED_FILE = "src/triangulated/05-diruniv.rzk.md"


class Inputs:
    def __init__(self, root, pins, corpus):
        if corpus["schema_version"] != 1 or corpus["revision"] != pins:
            raise ValueError("dependency report schema or corpus pin differs from the expected input")
        self.root = root
        self.rows = corpus["declarations"]
        self.sources = {}

    def get(self, name, path=None, caller=None):
        indices = (e["target"] for e in caller["direct_edges"]) if caller else range(len(self.rows))
        matches = [self.rows[i] for i in indices if self.rows[i]["name"] == name
                   and (path is None or self.rows[i]["source"]["path"] == path)]
        if len(matches) != 1:
            raise ValueError(f"expected one source declaration for {name}, got {len(matches)}")
        return matches[0]

    def evidence(self, row, fragment):
        source = row["source"]
        path = source["path"]
        if path not in self.sources:
            if path.startswith("dependencies/sHoTT/"):
                root = self.root / "dependencies/sHoTT"
                expected = report.UPSTREAM_SHOTT
            else:
                root = self.root
                expected = report.FORMALIZATIONS if source["repository"].endswith("rzk-formalizations") else report.ORG_SHOTT
            if source["revision"] != expected:
                raise ValueError(f"{path}: unexpected source revision")
            self.sources[path] = report.git(root, "show", f"{expected}:{source['source_path']}").split("\n")
        start, end = row["span"]["start"]["line"], row["span"]["end"]["line"]
        text = "\n".join(self.sources[path][start - 1:end])
        pattern = r"\s+".join(re.escape(word) for word in fragment.split())
        match = re.search(pattern, text)
        if not match:
            raise ValueError(f"{row['id']}: expected source fragment {fragment!r}")
        offsets = [0, *(m.end() for m in re.finditer("\n", text))]
        span = report.source_span(text, offsets, match.start(), match.end())
        for endpoint in span.values():
            endpoint["line"] += start - 1
        return {"declaration": row["id"], "span": span, "fragment": fragment}


def source_audit(inputs, corpus_name, base, bound):
    cases = []

    def record(name, row, batch, assumptions, gaps, modal_gaps=()):
        cases.append({"name": name, "target": row["id"], "assumptions": assumptions,
                      "unresolved": gaps, "unresolved_modal": modal_gaps, **batch.record(bound)})

    if corpus_name == "formalizations":
        marking = inputs.get("marking", MARKING_FILE)
        hom = inputs.get("hom", caller=marking)
        use = inputs.get("sends-marked-arrows-to-isos", MARKING_FILE)
        if inputs.get("marking", caller=use)["id"] != marking["id"]:
            raise ValueError("the marking use resolves to a different candidate")

        binder = inputs.evidence(marking, "( B : U)")
        quantifier = inputs.evidence(marking, "Σ (W : U)")
        source_and_target = inputs.evidence(marking, "Σ (src : W → B) , Σ (tgt : W → B)")
        arrow = inputs.evidence(marking, "(w : W) → hom B (src w) (tgt w)")
        hom_shape = inputs.evidence(hom, "( t : Δ¹) → A [")
        use_site = inputs.evidence(use, "( W : marking B)")
        marking_result = inputs.evidence(marking, ": U :=")
        inputs.evidence(hom, "( A : U)")

        def marking_batch(at_use):
            batch = Batch()
            b = batch.fresh("B")
            w = batch.fresh("marks_universe")
            h = batch.fresh("hom_argument")
            r = batch.fresh("marking_result")
            batch.add(b, "eq", base, "B is the schematic type parameter at the chosen input level", binder)
            batch.add(w, "eq", base, "W ranges over types in the same chosen object universe", quantifier)
            batch.inventory(succ(w))
            batch.add(b, "le", h, "instantiate hom at a fresh level admitting B by cumulativity", arrow)
            batch.inventory(succ(h))
            maps = batch.inventory(maximum(w, b))
            batch.add(maps, "le", r, "the two endpoint functions require product closure", source_and_target)
            arrows = batch.inventory(maximum(w, h))
            batch.add(arrows, "le", r, "dependent product of marked arrows", arrow)
            batch.add(h, "le", r, "hom has a shape-extension type at its input object level", hom_shape)
            minimum = batch.inventory(maximum(succ(w), maximum(maps, arrows)))
            batch.add(minimum, "le", r, "the iterated Sigma quantifies over U_w, whose type is U_(w+1)", quantifier)
            batch.add(r, "eq", succ(base), "test the advertised result universe one level above the input", marking_result)
            batch.inventory(succ(r))
            if at_use:
                u = batch.fresh("use_binder_classifier")
                batch.add(r, "le", u, "the type of W is the fresh marking B instance, with cumulativity", use_site)
                batch.inventory(succ(u))
            return batch

        assumptions = [
            "Pi and Sigma levels are bounded by the maximum of the domain and fiber levels.",
            "Shape extension with fixed endpoints in a type at level h stays at level h.",
            "Type classifiers are cumulative and U_i has type U_(i+1).",
        ]
        record("marking", marking, marking_batch(False), assumptions, [])
        record("markingUse", use, marking_batch(True), assumptions,
               ["Only the marking B parameter is recovered. Pattern elaboration, is-segal and is-iso-arrow are unexamined."])

        contradiction = Batch()
        domain = contradiction.fresh("quantified_universe")
        result = contradiction.fresh("result_universe")
        contradiction.add(succ(domain), "le", result, "Sigma formation includes the type of U_i", quantifier)
        contradiction.add(result, "eq", domain, "impose the same-level reading of source U as a test", marking_result)
        record("markingSameLevel", marking, contradiction, assumptions, [])
        cases[-1]["candidate"] = {
            "status": "demonstrated_conflict",
            "reason": "The two constraints imply i + 1 ≤ i for any natural i.",
        }
    else:
        s = inputs.get("S", DIRECTED_FILE)
        cov = inputs.get("is-a-cov", caller=s)
        use = inputs.get("S-b", DIRECTED_FILE)
        if inputs.get("S", caller=use)["id"] != s["id"]:
            raise ValueError("the S-b use resolves to a different candidate")
        quantified = inputs.evidence(s, "Σ (A : U)")
        result_site = inputs.evidence(s, ": U :=")
        premises = inputs.evidence(s, "uses (funext weakfunext)")
        cov_call = inputs.evidence(s, "(is-a-cov funext weakfunext) A")
        predicate = inputs.evidence(cov, "amazing-predicate is-covariant-arrow-II-Prop X")
        modal_type = inputs.evidence(use, ": ( ♭ U)")
        modal_call = inputs.evidence(use, "mod ♭ S")

        def directed_batch(at_use):
            batch = Batch()
            i = batch.fresh("objects_universe")
            argument = batch.fresh("covariant_argument")
            fiber = batch.fresh("covariant_predicate")
            r = batch.fresh("S_result")
            batch.add(i, "eq", base, "A varies over types in the chosen object universe", quantified)
            batch.add(i, "le", argument, "instantiate is-a-cov at a fresh level admitting A", cov_call)
            batch.add(fiber, "eq", argument, "take the assumed upper bound for the modal covariance predicate", predicate)
            batch.add(argument, "eq", i, "test a predicate instance at the chosen input level", premises)
            batch.add(maximum(succ(i), fiber), "le", r, "Sigma formation over U_i and the predicate fiber", quantified)
            batch.add(r, "eq", succ(base), "test the result universe one level above the input", result_site)
            batch.inventory(succ(i))
            batch.inventory(succ(r))
            if at_use:
                u = batch.fresh("flat_classifier_argument")
                batch.add(r, "le", u, "the operand S must inhabit the classifier of mod ♭", modal_call)
                batch.add(u, "eq", r, "test a level-preserving modal introduction instance", modal_type)
                batch.inventory(succ(u))
            return batch

        assumptions = [
            "Sigma levels are bounded by the maximum and U_i has type U_(i+1).",
            "Conditional is-a-cov instance: its predicate fiber is small at the chosen input universe.",
            "FunExt and WeakFunExt are supplied premises with compatible instances.",
        ]
        gaps = ["Size and lock rules for amazing-predicate and is-covariant-arrow-II-Prop are unresolved."]
        record("directedS", s, directed_batch(False), assumptions, [], gaps)
        record("directedSUse", use, directed_batch(True),
               assumptions + ["Conditional level-preserving flat on the classifier and modal introduction."],
               [], gaps + ["The rule interpreting mod ♭ at a universe, its lock, and stability have not been replayed."])
    return cases


def coverage(corpus, cases):
    targets = {case["target"]: case for case in cases if case["candidate"]["status"] != "demonstrated_conflict"}
    skipped = []
    counts = Counter()
    for row in corpus["declarations"]:
        case = targets.get(row["id"])
        if case is None:
            if row["kind"] in {"assumption", "section_variable"}:
                reason = "standalone_source_hypothesis"
                counts["skipped_hypotheses"] += 1
            else:
                reason = "outside_supported_source_templates"
                counts["unsupported_forms"] += 1
            skipped.append({"id": row["id"], "reason": reason})
            counts["skipped"] += 1
        elif case["unresolved"] or case["unresolved_modal"] or case["candidate"]["status"] != "valuation_found":
            counts["unresolved"] += 1
        else:
            counts["conditional_constraints_checked"] += 1
    conflicts = sum(case["candidate"]["status"] == "demonstrated_conflict" for case in cases)
    return {"counts": dict(counts), "demonstrated_conflict_scenarios": conflicts,
            "dependency_coverage": corpus["coverage"], "dependency_gaps": corpus["gaps"], "skipped": skipped}


def lean_replay(cases):
    output = ["import RzkCore.Instantiation\n\nopen RzkCore"]
    for case in cases:
        output.append(lean_batch(case["name"], case))
    output.append(r"""
theorem markingSameLevelImpossible (ρ : Nat → Nat)
    (h : ∀ c ∈ markingSameLevelConstraints, c.holds ρ) : False := by
  have need := h (.le (.succ (.var 0)) (.var 1)) (by simp [markingSameLevelConstraints])
  have same := h (.eq (.var 1) (.var 0)) (by simp [markingSameLevelConstraints])
  change ρ 0 + 1 ≤ ρ 1 at need
  change ρ 1 = ρ 0 at same
  rw [same] at need
  exact Nat.not_succ_le_self _ need

#print axioms markingSameLevelImpossible
""")
    if any(case["name"] == "marking" and case["candidate"]["status"] == "valuation_found" for case in cases):
        output.append(r"""
example : checkUniverseBounds markingArity markingValuation markingConstraints
    (markingHeight - 1) markingLevels = false := by decide

-- Scope and kind replay for one supplied B, using a raw universe judgment.
private def markingSignature : SchemaSignature :=
  ⟨markingArity, markingConstraints, markingLevels, [.objectType]⟩

private def markingInstance : SchemaInstance where
  values := markingValues
  height := markingHeight
  args := [.objectType (.univ (.var 0))]
  judgment := .isType ⟨[], [], []⟩ (.univ (.var 0)) (.succ (.var 0))

example : markingInstance.check [] markingSignature = true := by decide
#print axioms SchemaInstance.check_iff
#print axioms checkUniverseBounds_iff
""")
    return "\n\n".join(output) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dependency-report", required=True, type=Path)
    parser.add_argument("--formalizations", required=True, type=Path)
    parser.add_argument("--shott", required=True, type=Path)
    parser.add_argument("--level", type=int, default=1)
    parser.add_argument("--search-bound", type=int, default=4)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--lean-output", required=True, type=Path)
    args = parser.parse_args()
    if args.level < 0 or args.search_bound < 0:
        parser.error("the base level and search bound must be natural numbers")
    base = ZERO
    for _ in range(args.level):
        base = succ(base)
    with args.dependency_report.open(encoding="utf-8") as stream:
        dependency_data = json.load(stream)
    data = {}
    for name, pin in PINS.items():
        corpus = dependency_data[name]
        cases = source_audit(Inputs(getattr(args, name), pin, corpus), name, base, args.search_bound)
        data[name] = {"revision": pin, "cases": cases, **coverage(corpus, cases)}
    args.lean_output.write_text(lean_replay([case for result in data.values() for case in result["cases"]]))
    with args.output.open("w", encoding="utf-8") as stream:
        json.dump(data, stream, ensure_ascii=False, indent=2)
        stream.write("\n")


if __name__ == "__main__":
    main()
