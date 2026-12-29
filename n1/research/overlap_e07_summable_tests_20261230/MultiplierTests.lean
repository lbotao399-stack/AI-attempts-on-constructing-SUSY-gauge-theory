import SharpTests

/-!
# Retained-variable multipliers after the physical variation

A multiplier may vary with the assignment, the test and the mode.
It acts on the *output*. No differentiation of the multiplier is used.
-/
noncomputable section
open Finset Filter Topology
namespace E07.Review

variable {p : ℕ} {A U 𝕜 V W X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]
    [NormedAddCommGroup X]

/-- Absolute convergence of every retained post-multiplied reading and
a uniform bound on the sum of their independent suprema. The common
estimate is required only on the modes. -/
theorem multiplier_assignment (s : Finset A) (μ : A → (Fin p → ℤ) → V)
    (M : A → U → (Fin p → ℤ) → V →L[𝕜] W) (ψ : (Fin p → ℤ) → X)
    (h : ℕ) {C K b : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (common : ∀ v, ∑ i ∈ s, ‖μ i v‖ ≤ b * ‖ψ v‖)
    (coeff : ∀ i ∈ s, ∀ u v, ‖M i u v‖ ≤ envelope h C v)
    (growth : ∀ v, ‖ψ v‖ ≤ K * ((freq v : ℝ) + 1) ^ h) :
    (∀ i ∈ s, ∀ u, Summable (fun v => ‖M i u v (μ i v)‖) ∧
      Summable (fun v => M i u v (μ i v))) ∧
    ∑ i ∈ s, sSup (Set.range (fun u => ‖∑' v, M i u v (μ i v)‖)) ≤
      b * (C * K * (2 * 4^p)) := by
  let a (i : A) (v : Fin p → ℤ) := envelope h C v * ‖μ i v‖
  have pos (v : Fin p → ℤ) : 0 ≤ envelope h C v := by unfold envelope; positivity
  have ha (i v) : 0 ≤ a i v := mul_nonneg (pos v) (norm_nonneg _)
  have st := summable_tests h hC ψ growth
  have row (i : A) (hi : i ∈ s) : Summable (a i) := by
    apply Summable.of_nonneg_of_le (ha i) _ (st.mul_left b)
    intro v
    rw [mul_left_comm b]
    exact mul_le_mul_of_nonneg_left
      ((single_le_sum (fun k _ => norm_nonneg (μ k v)) hi).trans (common v)) (pos v)
  have bound (i : A) (hi : i ∈ s) (u : U) (v : Fin p → ℤ) :
      ‖M i u v (μ i v)‖ ≤ a i v :=
    ((M i u v).le_opNorm _).trans (mul_le_mul_of_nonneg_right (coeff i hi u v) (norm_nonneg _))
  have absSum (i : A) (hi : i ∈ s) (u : U) : Summable fun v => ‖M i u v (μ i v)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (bound i hi u) (row i hi)
  refine ⟨fun i hi u => ⟨absSum i hi u, (absSum i hi u).of_norm⟩, ?_⟩
  calc
    _ ≤ ∑ i ∈ s, ∑' v, a i v := by
      refine sum_le_sum fun i hi => Real.sSup_le ?_ (tsum_nonneg (ha i))
      rintro _ ⟨u,rfl⟩
      exact (norm_tsum_le_tsum_norm (absSum i hi u)).trans
        ((absSum i hi u).tsum_le_tsum (bound i hi u) (row i hi))
    _ = ∑' v, ∑ i ∈ s, a i v := (Summable.tsum_finsetSum row).symm
    _ ≤ ∑' v, b * (envelope h C v * ‖ψ v‖) := by
      refine (summable_sum row).tsum_le_tsum (fun v => ?_) (st.mul_left b)
      unfold a
      rw [← mul_sum, mul_left_comm b]
      exact mul_le_mul_of_nonneg_left (common v) (pos v)
    _ ≤ _ := by
      rw [st.tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (tests_total h hC hK ψ growth) hb

#print axioms E07.Review.multiplier_assignment
end E07.Review
