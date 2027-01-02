import InteriorJets.OneBlock

/-! A single bound through the prescribed order works for all arguments in the fixed vector block, including both constant regions. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open Guarded Filter Topology
open scoped ContDiff
variable {χ : Type} [Fintype χ] {a b : ℝ} (h : a^2 < b^2)

include h in
theorem one_order (χ : Type) [Fintype χ] (k : ℕ) :
    ∃ C : ℝ, ∀ v : χ → ℝ, ‖iteratedFDeriv ℝ k (fixed a b) v‖ ≤ C := by
  have hc : Continuous (fun v : χ → ℝ => iteratedFDeriv ℝ k (fixed a b) v) :=
    ContDiff.continuous_iteratedFDeriv (n := ∞)
      (WithTop.coe_le_coe.mpr (show (k:ℕ∞) ≤ ⊤ from le_top)) fixed_smooth
  obtain ⟨c,hc⟩ := (isCompact_closedBall (0 : χ → ℝ) |b|).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max c 0,fun v => ?_⟩
  by_cases hv : ‖v‖ ≤ |b|
  · exact (hc v (by simpa using hv)).trans (le_max_left _ _)
  rw [outside_ball h k (lt_of_not_ge hv),norm_zero]
  exact le_max_right _ _

include h in
theorem finite_orders (χ : Type) [Fintype χ] (K : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k ≤ K, ∀ v : χ → ℝ, ‖iteratedFDeriv ℝ k (fixed a b) v‖ ≤ C := by
  choose c hc using fun k => one_order h χ k
  refine ⟨1 + ∑ k ∈ Finset.range (K+1), |c k|,le_add_of_nonneg_right (by positivity),?_⟩
  intro k hk v
  exact (hc k v).trans ((le_abs_self _).trans ((Finset.single_le_sum
    (f := fun i => |c i|) (fun i _ => abs_nonneg (c i)) (Finset.mem_range.mpr
      (Nat.lt_succ_of_le hk))).trans (le_add_of_nonneg_left zero_le_one)))

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.one_order
#print axioms XuGap.InteriorJets.finite_orders
