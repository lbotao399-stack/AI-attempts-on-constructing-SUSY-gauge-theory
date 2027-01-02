import OccupiedCover.FullPrice

/-! Merge the regular anchor sum and the forced hit sum on their existing occurrence list. Forced occurrences charge only their assigned physical anchor for this estimate. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {Ω K Y I : Type} {α s q h B R η : ℝ} {d : I → ℕ}
    [Fintype K] [Fintype Y] [LinearOrder Y]
    (A : Paths Ω α K Y) (C : Paths Ω α K K) (key : ∀ i, Fin (d i) ↪ K) (k : ℕ)
    {a m : ℕ} [NeZero m] (root : I → Site m) (old : I → Finset (Site m)) (c : Ω → I → ℂ)

variable {ηr ηf width : ℝ}

def oldPrice (a : ℕ) (x : Ω) (i : I) :=
  Real.exp (coverNumber a (old i)) * ‖c x i‖

theorem incoming (forced : I → Prop) (base : ∀ i, root i ∈ old i)
    (regular : ∀ x u (v : Finset I), (∀ i ∈ v, ¬ forced i ∧ root i = u) →
      ∑ i ∈ v, oldPrice old c a x i ≤ ηr)
    (flagged : ∀ x u (v : Finset I), (∀ i ∈ v, forced i ∧ u ∈ old i) →
      ∑ i ∈ v, oldPrice old c a x i ≤ ηf)
    (hw : 0 ≤ width) (small : width ≤ 1) :
    anchorPay root old c a width (ηr+ηf) d := by
  classical
  intro x u v e
  have r := regular x u (v.filter (fun i => ¬ forced i)) (by
    intro i hi
    exact ⟨(Finset.mem_filter.mp hi).2,e i (Finset.mem_filter.mp hi).1⟩)
  have f := flagged x u (v.filter forced) (by
    intro i hi
    exact ⟨(Finset.mem_filter.mp hi).2,(e i (Finset.mem_filter.mp hi).1) ▸ base i⟩)
  have q := add_le_add f r
  rw [Finset.sum_filter_add_sum_filter_not,add_comm ηf] at q
  exact (Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (pow_le_one₀ hw small)).trans q

theorem width_small (pr : 0 < R) (s q B : ℝ) (e : widthCost s q 1 B ≤ R^3) :
    widthCost s q 1 B/R^3 ≤ 1 :=
  (div_le_one (pow_pos pr _)).mpr e

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.oldPrice
#print axioms XuGap.OccupiedCover.incoming
#print axioms XuGap.OccupiedCover.width_small
