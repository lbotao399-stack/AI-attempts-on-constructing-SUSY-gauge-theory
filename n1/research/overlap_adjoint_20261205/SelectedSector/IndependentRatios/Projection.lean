import IndependentRatios.Split

/-! Combine the two coordinate injections. Positive definiteness rules out a shared coordinate when every cross entry vanishes. -/
namespace XuGap.IndependentRatios
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix MagneticGrid
open scoped ENNReal
variable {G I J : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {C Q : Matrix G G ℝ} {β : ℂ}
variable {V : Matrix (I ⊕ J) (I ⊕ J) ℝ}
variable (p : C.PosDef) (a : I ↪ G) (b : J ↪ G) (d : ∀ i j, C (a i) (b j) = 0)
  (hb : 0 < β.re) {f : (I → ℝ) → ℂ} {h : (J → ℝ) → ℂ}
  (hf : Measurable f) (hh : Measurable h)

omit [DecidableEq G] [DecidableEq I] [DecidableEq J] [Fintype G] [Fintype I] [Fintype J] in
def both (p : C.PosDef) (a : I ↪ G) (b : J ↪ G) (d : ∀ i j, C (a i) (b j) = 0) :
    (I ⊕ J) ↪ G where
  toFun := Sum.elim a b
  inj' := by
    have ne (i j) : a i ≠ b j := by
      intro e
      have v := d i j
      rw [e] at v
      exact p.diag_pos.ne' v
    rintro (i|j) (k|l) he
    · exact congrArg Sum.inl (a.injective he)
    · exact (ne i l he).elim
    · exact (ne k j he.symm).elim
    exact congrArg Sum.inr (b.injective he)

include p d hb hf hh in
theorem selected
    (u : Integrable fun x => originalJoinedDensity944 (C.submatrix a a)⁻¹ β x * f x)
    (v : Integrable fun y => originalJoinedDensity944 (C.submatrix b b)⁻¹ β y * h y) :
    let F := fun z => originalJoinedDensity944 C⁻¹ β z * (f (z ∘ a) * h (z ∘ b))
    Integrable F ∧ (∫ z, F z) =
      (∫ x, originalJoinedDensity944 (C.submatrix a a)⁻¹ β x * f x) *
      (∫ y, originalJoinedDensity944 (C.submatrix b b)⁻¹ β y * h y) := by
  let e := both p a b d
  let q := fun z : (I ⊕ J) → ℝ => f (z ∘ Sum.inl) * h (z ∘ Sum.inr)
  have m : Measurable q :=
    (hf.comp (show Measurable (fun z : (I ⊕ J) → ℝ => z ∘ Sum.inl) by fun_prop)).mul
      (hh.comp (show Measurable (fun z : (I ⊕ J) → ℝ => z ∘ Sum.inr) by fun_prop))
  have w := split (p.submatrix e.injective) d hb (f:=f) (h:=h) u v
  have z := GaussianProjection.signed p e hb m w.1
  exact ⟨z.1,z.2.trans w.2⟩

end
end XuGap.IndependentRatios
#print axioms XuGap.IndependentRatios.both
#print axioms XuGap.IndependentRatios.selected
