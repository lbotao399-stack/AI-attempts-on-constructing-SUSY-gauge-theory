import OccupiedCover.Budget

/-! Read regular anchor and forced hit budgets as coefficientwise envelopes on the full chart, as required before selecting a simultaneous rare event. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
variable {Ω I : Type} {m : ℕ} [NeZero m] (root : I → Site m) (old : I → Finset (Site m))
    (forced : I → Prop) (r : ℕ) (n : I → ℕ) {ηr ηf h : ℝ} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (base : ∀ i, root i ∈ old i)
    (regular : ∀ y (v : Finset I), (∀ i ∈ v, ¬ forced i ∧ root i = y) →
      ∑ i ∈ v, Real.exp (coverNumber r (old i)) * w i ≤ ηr)
    (flagged : ∀ y (v : Finset I), (∀ i ∈ v, forced i ∧ y ∈ old i) →
      ∑ i ∈ v, Real.exp (coverNumber r (old i)) * w i ≤ ηf)
    (hn : 0 ≤ h) (small : h ≤ 1)

include hw base regular flagged hn small in
theorem at_anchor (y : Site m) (v : Finset I) (a : ∀ i ∈ v, root i = y) :
    ∑ i ∈ v, Real.exp (coverNumber r (old i)) * w i * h^(n i) ≤ ηr + ηf := by
  let c := fun (_ : Unit) (i : I) => (w i : ℂ)
  have cost (i : I) : oldPrice old c r () i = Real.exp (coverNumber r (old i)) * w i := by
    simp [oldPrice,c,Real.norm_of_nonneg (hw i)]
  have p : anchorPay root old c r h (ηr+ηf) n := by
    refine incoming root old c forced base ?_ ?_ hn small
    · rintro ⟨⟩ z u e
      simp_rw [cost]
      exact regular z u e
    · rintro ⟨⟩ z u e
      simp_rw [cost]
      exact flagged z u e
  simpa only [c,Complex.norm_real,Real.norm_of_nonneg (hw _)] using p () y v a

include hw base regular flagged hn small in
theorem on_chart (a : Ω → I → ℂ) (hc : ∀ x i, ‖a x i‖ ≤ w i) :
    anchorPay root old a r h (ηr+ηf) n := by
  intro x y v e
  refine le_trans ?_ (at_anchor root old forced r n w hw base regular flagged hn small y v e)
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hc x i) (Real.exp_pos _).le) (pow_nonneg hn _)

end
end XuGap.Guarded
#print axioms XuGap.Guarded.at_anchor
#print axioms XuGap.Guarded.on_chart
