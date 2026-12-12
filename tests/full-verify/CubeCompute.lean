import RzkCore.ShapeTyping
import Semantics.ShapeContexts

open RzkCore

namespace CubeCompute

private def Ξ : CubeCtx := [.unit, .unit, .interval, .interval, .prod .interval .interval]
private def u := CubeTerm.var 0
private def v := CubeTerm.var 1
private def i := CubeTerm.var 2
private def j := CubeTerm.var 3
private def p := CubeTerm.var 4

example : verifyTopeCert Ξ [] .unitUnique (.eq u .star) = true := rfl
example : verifyTopeCert Ξ [] .unitUnique (.eq u v) = true := rfl
example : verifyTopeCert Ξ [] .unitUnique (.eq (.snd (.pair i u)) v) = true := rfl
example : verifyTopeCert Ξ [] .unitUnique (.eq i .zero) = false := rfl
example : verifyTopeCert Ξ [] .unitUnique (.eq u i) = false := rfl
example : verifyTopeCert Ξ [] .unitUnique (.eq u (.var 5)) = false := rfl

example : verifyTopeCert Ξ [] .fstBeta (.eq (.fst (.pair i j)) i) = true := rfl
example : verifyTopeCert Ξ [] .fstBeta (.eq (.fst (.pair i j)) j) = false := rfl
example : verifyTopeCert Ξ [] .sndBeta (.eq (.snd (.pair i j)) j) = true := rfl
example : verifyTopeCert Ξ [] .sndBeta (.eq (.snd (.pair i j)) i) = false := rfl
example : verifyTopeCert Ξ [] .sndBeta
    (.eq (.snd (.pair u (.pair i j))) (.pair i j)) = true := rfl

-- Even a discarded coordinate must be scoped and well sorted.
example : verifyTopeCert Ξ [] .fstBeta (.eq (.fst (.pair i (.var 5))) i) = false := rfl
example : verifyTopeCert Ξ [] .sndBeta (.eq (.snd (.pair (.fst i) j)) j) = false := rfl
example : verifyTopeCert Ξ [] (.eqTrans (.fst (.pair i j)) (.eqSymm .fstBeta) .fstBeta)
    (.eq i i) = true := rfl
example : verifyTopeCert Ξ [] (.eqTrans (.fst (.pair i (.var 5))) (.eqSymm .fstBeta) .fstBeta)
    (.eq i i) = false := rfl

example : verifyTopeCert Ξ [] .prodEta (.eq (.pair (.fst p) (.snd p)) p) = true := rfl
example : verifyTopeCert Ξ [] (.eqSymm .prodEta) (.eq p (.pair (.fst p) (.snd p))) = true := rfl
example : verifyTopeCert Ξ [] .prodEta (.eq (.pair (.snd p) (.fst p)) p) = false := rfl
example : verifyTopeCert Ξ [] .prodEta (.eq (.pair (.fst p) (.snd (.pair i j))) p) = false := rfl
example : verifyTopeCert Ξ [] .prodEta (.eq (.pair (.fst i) (.snd i)) i) = false := rfl

-- Substitute a concrete pair for a product variable in all four rules at once.
private def laws (t : CubeTerm) : Tope :=
  .conj (.eq (.fst t) .star)
    (.conj (.eq (.pair (.fst t) (.snd t)) t)
      (.eq (.pair (.fst (.pair t .zero)) (.snd (.pair .star t))) (.pair t t)))

private def cert : TopeCert := .conjIntro .unitUnique (.conjIntro .prodEta (.eqPair .fstBeta .sndBeta))

private theorem checked : verifyTopeCert [.prod .unit .interval] [] cert (laws (.var 0)) = true :=
  rfl

private def σ : CubeSubst [] [.prod .unit .interval] := CubeSubst.single (.pair .star .one)

example : verifyTopeCert [] [] cert (laws (.pair .star .one)) = true :=
  verifyTopeCert_subst σ checked

example : TopeEntails [] [] (laws (.pair .star .one)) :=
  (verifyTopeCert_sound checked).subst σ

open Semantics Semantics.ShapeContexts

example (D : DirectedInterval) {a b : Nat} (ρ : Points (D.diagram.obj a b) [.prod .unit .interval]) :
    holds D ρ.1 (laws (.var 0)) :=
  certificate_sound D checked ρ (by simp [satisfies])

#print axioms TopeEntails.subst
#print axioms TopeEntails.weaken
#print axioms TopeEntails.refine
#print axioms verifyTopeCert_sound
#print axioms verifyTopeCert_sorted
#print axioms verifyTopeCert_subst
#print axioms entails_sound
#print axioms certificate_sound

end CubeCompute
