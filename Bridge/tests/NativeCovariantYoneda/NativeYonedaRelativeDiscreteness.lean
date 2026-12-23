import NativeYonedaDiscreteParameters
open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
namespace NativeYoneda.RelativeFlat
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- Relative simplex-uniqueness, *not* an assertion based on mere homotopy
0-truncation: a simplex is fixed by its initial vertex and its image. -/
def Determined {D B : SSet.{u}} (p : D ⟶ B) : Prop :=
  ∀ d : SimplexCategoryᵒᵖ, Function.Injective
    (fun x : D.obj d => (D.map (⦋0⦌.const d.unop 0).op x,p.app _ x))
private theorem sd₀ (T : SSet.{u}) : T.σ (0:Fin 1) ≫ T.δ (0:Fin 2) = 𝟙 _ :=
  T.δ_comp_σ_self (i:=(0:Fin 1))
private theorem sd₁ (T : SSet.{u}) : T.σ (0:Fin 1) ≫ T.δ (1:Fin 2) = 𝟙 _ :=
  T.δ_comp_σ_succ (i:=(0:Fin 1))
private theorem first₁ : ⦋0⦌.const ⦋1⦌ 0 = SimplexCategory.δ (1:Fin 2) := by decide
private theorem sd₀_ap (T : SSet.{u}) (v : T _⦋0⦌) : T.δ 0 (T.σ 0 v) = v :=
  ConcreteCategory.congr_hom (sd₀ T) v
private theorem sd₁_ap (T : SSet.{u}) (v : T _⦋0⦌) : T.δ 1 (T.σ 0 v) = v :=
  ConcreteCategory.congr_hom (sd₁ T) v
/-- Any edge over an explicitly degenerate base edge is actually degenerate.
This is the strictness used in the subsequent cylinder argument. -/
theorem edge_eq {D B : SSet.{u}} (p : D ⟶ B) (h : Determined p)
    (e : D _⦋1⦌) (q : B _⦋0⦌) (he : p.app _ e = B.σ 0 q) :
    e = D.σ 0 (D.δ 1 e) := by
  apply h (op ⦋1⦌); apply Prod.ext
  · rw [first₁]
    change D.δ 1 e = D.δ 1 (D.σ 0 (D.δ 1 e))
    exact (sd₁_ap D _).symm
  · change p.app _ e = p.app _ (D.σ 0 (D.δ 1 e))
    have s := p.naturality_apply (SimplexCategory.σ (0:Fin 1)).op (D.δ 1 e)
    have t := p.naturality_apply (SimplexCategory.δ (1:Fin 2)).op e
    change p.app _ (D.δ 1 e) = B.δ 1 (p.app _ e) at t
    rw [he,sd₁_ap] at t
    change p.app _ (D.σ 0 (D.δ 1 e)) = B.σ 0 (p.app _ (D.δ 1 e)) at s
    rw [s,t,he]
theorem stationary {D B I : SSet.{u}} (p : D ⟶ B) (hp : Determined p)
    {s t : I _⦋0⦌} (a : SSet.Edge s t) (K M : SSet.{u}) (F : K ⊗ (M ⊗ I) ⟶ D)
    (f : K ⟶ B) (over : F ≫ p = fst K (M ⊗ I) ≫ f) :
    (K ◁ lift (𝟙 M) (SSet.const s)) ≫ F = (K ◁ lift (𝟙 M) (SSet.const t)) ≫ F := by
  let l : K ⊗ M ⟶ D := K ◁ lift (𝟙 M) (SSet.const s) ≫ F
  let r : K ⊗ M ⟶ D := K ◁ lift (𝟙 M) (SSet.const t) ≫ F
  have over' (d) (x : (K ⊗ (M ⊗ I)).obj d) : p.app d (F.app d x) = f.app d x.1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app over d) x
  have vert (x : (K ⊗ M) _⦋0⦌) : l.app _ x = r.app _ x := by
    obtain ⟨k,m⟩ := x
    let w : (K ⊗ (M ⊗ I)) _⦋1⦌ := (K.σ 0 k,(M.σ 0 m,a.edge))
    have b := (over' _ w).trans (f.naturality_apply (SimplexCategory.σ (0:Fin 1)).op k)
    have ed := edge_eq p hp (F.app _ w) _ b
    have faces : D.δ 0 (F.app _ w) = D.δ 1 (F.app _ w) := by
      conv_lhs => rw [ed]
      exact sd₀_ap D _
    have q₀ := F.naturality_apply (SimplexCategory.δ (0:Fin 2)).op w
    have q₁ := F.naturality_apply (SimplexCategory.δ (1:Fin 2)).op w
    change F.app _ (K.δ 0 (K.σ 0 k),(M.δ 0 (M.σ 0 m),I.δ 0 a.edge)) = D.δ 0 (F.app _ w) at q₀
    change F.app _ (K.δ 1 (K.σ 0 k),(M.δ 1 (M.σ 0 m),I.δ 1 a.edge)) = D.δ 1 (F.app _ w) at q₁
    simp only [sd₀_ap,sd₁_ap] at q₀ q₁
    rw [a.tgt_eq,faces] at q₀
    rw [a.src_eq] at q₁
    have hz (x : I _⦋0⦌) : (SSet.const (X:=M) x).app _ m = x := by
      change I.map (⦋0⦌.const ⦋0⦌ 0).op x = x
      have e : ⦋0⦌.const ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
      simp [e]
    change F.app _ (k,(m,(SSet.const (X:=M) s).app _ m)) = F.app _ (k,(m,(SSet.const (X:=M) t).app _ m))
    rw [hz,hz]; exact q₁.trans q₀.symm
  change l = r
  apply SSet.hom_ext; intro d
  apply ConcreteCategory.hom_ext; intro w
  apply hp d; apply Prod.ext
  · change D.map _ (l.app d w) = D.map _ (r.app d w)
    rw [← l.naturality_apply,← r.naturality_apply]; exact vert _
  · exact (over' d ((K ◁ lift (𝟙 M) (SSet.const s)).app d w)).trans
      (over' d ((K ◁ lift (𝟙 M) (SSet.const t)).app d w)).symm
theorem id_determined (B : SSet.{u}) : Determined (𝟙 B) :=
  fun _ _ _ e => congrArg Prod.snd e
theorem proj_determined (B D : SSet.{u}) (hD : Flat.LocallyConstant D) :
    Determined (fst B D) := by
  intro d x y e
  obtain ⟨b,x⟩ := x; obtain ⟨c,y⟩ := y
  apply Prod.ext
  · exact congrArg Prod.snd e
  · let r := (⦋0⦌.const d.unop 0).op
    let : IsIso (D.map r) := hD _
    apply (mono_iff_injective (D.map r)).1 inferInstance
    exact congrArg (fun z => z.1.2) e
end
end NativeYoneda.RelativeFlat
#print axioms NativeYoneda.RelativeFlat.stationary
