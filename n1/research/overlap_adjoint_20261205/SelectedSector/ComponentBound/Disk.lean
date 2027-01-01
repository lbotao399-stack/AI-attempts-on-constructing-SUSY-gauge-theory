import ComponentBound.Reserve

/-! Equation (19.1) for a physical selection. Charge Gaussian variables together with the actual frozen chart ratios, separately on the complete constituent covers. -/
namespace XuGap.ComponentBound
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
open ActualFiniteSU2OverlapU01 (Link)
open Guarded (location directions)
open SeedBudget (projected)
variable {l m r : ℕ} [NeZero l] [NeZero m]
    {Λ I J : Type} [Fintype Λ] [Fintype I] [Fintype J]
    (o : Index) (X : Λ → Finset (Site m)) (A : Finset (Site m))
open Filter Topology
open SeedBudget (chart)
variable {β : ℂ} {g M c b ε η : ℝ}
    (links : J ↪ Link (l*m)) (order : J × Fin 3 ≃ I) (fr : Finset (Link (l*m)))
    (split : ∀ i, links i ∉ fr)
    (used : ∀ i, projected l m o (links i) ∈ Finset.univ.biUnion X)
    (held : ∀ e ∈ fr, projected l m o e ∈ Finset.univ.biUnion X)
    (hm : 0 < M) (hc : 0 ≤ c) (low : M/3 ≤ β.re) (dist : ‖β-(b:ℂ)‖ ≤ c*M^(1-ε))
    (hg : 0 < g) (ok : rate l c ε M r ≤ η)

include order split used held hm hc low dist hg ok in
theorem disk_bound (j : Link (l*m) → ℝ) (hj : ∀ e ∈ fr, 0 < j e) :
    phase (β*(g:ℂ)^2) (Fintype.card I) *
      (∏ e ∈ fr, ‖(chart (j e) β)⁻¹‖ / ‖(chart (j e) (β.re:ℂ))⁻¹‖) ≤
        ∏ i, Real.exp (η*coverNumber r (X i)) := by
  have h := joint o X r links order fr split used held
  have hr : 0 < β.re := by linarith
  refine (all_cost fr j hj hr hg _).trans
    ((phase_cost l _ _ _ hm hc low dist h).trans ?_)
  rw [← Real.exp_sum,← Finset.mul_sum]
  unfold footprint
  rw [Nat.cast_sum]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ok (by positivity))

include order split used held hm hc low dist hg ok in
theorem regular_phase :
    phase (β*(g:ℂ)^2) (Fintype.card I) ≤ Real.exp (η * footprint X r) := by
  have h := joint o X r links order fr split used held
  have hs : (Fintype.card I:ℝ) + 3*((0:ℕ):ℝ) ≤ 12*(l:ℝ)^4*(2*(r:ℝ)+1)^4*footprint X r := by
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by simp) (by norm_num))).trans h
  have hr : 0 < β.re := by linarith
  refine (effective hr hg _).trans ?_
  simpa only [Nat.cast_zero,mul_zero,add_zero] using
    (phase_cost l _ _ _ hm hc low dist hs).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ok (Nat.cast_nonneg _)))

end
end XuGap.ComponentBound
#print axioms XuGap.ComponentBound.disk_bound
#print axioms XuGap.ComponentBound.regular_phase
