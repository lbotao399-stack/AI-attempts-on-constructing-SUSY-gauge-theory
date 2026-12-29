import AssignmentLimit
import DyadicWeights

/-!
# Assignment estimates from coefficient decay and basis growth

Assume the actual localized test expansion, the two pointwise estimates
from integration by parts and the common test bound. Summability and
convergence of the separate suprema are conclusions.
-/
noncomputable section
open Finset Filter Topology
namespace E07.Review

variable {p : ℕ} {A U 𝕜 V X : Type*} [NormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The retained Fourier basis uses the max-coordinate frequency. -/
def envelope (h : ℕ) (C : ℝ) (v : Fin p → ℤ) : ℝ :=
  C / ((freq v : ℝ) + 1) ^ (h + (p+1))

theorem test_cost (h : ℕ) {C K : ℝ} (hC : 0 ≤ C) (ψ : (Fin p → ℤ) → X)
    (growth : ∀ v, ‖ψ v‖ ≤ K * ((freq v : ℝ) + 1) ^ h) (v : Fin p → ℤ) :
    envelope h C v * ‖ψ v‖ ≤ (C * K) * cost v := by
  have hp : (freq v : ℝ) + 1 ≠ 0 := by positivity
  calc
    _ ≤ envelope h C v * (K * ((freq v : ℝ) + 1) ^ h) :=
      mul_le_mul_of_nonneg_left (growth v) (by unfold envelope; positivity)
    _ = _ := by
      unfold envelope cost
      rw [pow_add]
      field_simp
      ring

theorem summable_tests (h : ℕ) {C K : ℝ} (hC : 0 ≤ C) (ψ : (Fin p → ℤ) → X)
    (growth : ∀ v, ‖ψ v‖ ≤ K * ((freq v : ℝ) + 1) ^ h) :
    Summable fun v => envelope h C v * ‖ψ v‖ := by
  exact Summable.of_nonneg_of_le (by intro v; unfold envelope; positivity)
    (test_cost h hC ψ growth) ((dyadic_cost p).1.mul_left (C * K))

theorem tests_total (h : ℕ) {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (ψ : (Fin p → ℤ) → X) (growth : ∀ v, ‖ψ v‖ ≤ K * ((freq v : ℝ) + 1) ^ h) :
    (∑' v, envelope h C v * ‖ψ v‖) ≤ C * K * (2 * 4^p) := by
  obtain ⟨summable,bound⟩ := dyadic_cost p
  refine ((summable_tests h hC ψ growth).tsum_le_tsum (test_cost h hC ψ growth)
    (summable.mul_left (C*K))).trans ?_
  rw [summable.tsum_mul_left]
  exact mul_le_mul_of_nonneg_left bound (mul_nonneg hC hK)

theorem smooth_assignment (s : Finset A) (T : A → X →ₗ[𝕜] V)
    (ψ : (Fin p → ℤ) → X) (f : U → X) (c : U → (Fin p → ℤ) → 𝕜)
    (h : ℕ) {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) {b : ℝ} (hb : 0 ≤ b)
    (common : ∀ x, ∑ i ∈ s, ‖T i x‖ ≤ b * ‖x‖)
    (basis : ∀ u, HasSum (fun v => c u v • ψ v) (f u))
    (coeff : ∀ u v, ‖c u v‖ ≤ envelope h C v)
    (growth : ∀ v, ‖ψ v‖ ≤ K * ((freq v : ℝ) + 1) ^ h) :
    ∑ i ∈ s, sSup (Set.range (fun u => ‖T i (f u)‖)) ≤
      b * (C * K * (2 * 4^p)) := by
  refine (linear_to_assigned s T ψ f c (envelope h C) b common basis
    (by intro v; unfold envelope; positivity) coeff (summable_tests h hC ψ growth)).trans ?_
  exact mul_le_mul_of_nonneg_left (tests_total h hC hK ψ growth) hb

/-- Both the map and the finite set of assignments may vary along the
filter. No additional factor depending on their cardinality appears. -/
theorem smooth_assignment_limit {N : Type*} (l : Filter N) (s : N → Finset A)
    (T : N → A → X →ₗ[𝕜] V) (ψ : (Fin p → ℤ) → X) (f : U → X)
    (c : U → (Fin p → ℤ) → 𝕜) (h : ℕ) {C K : ℝ} (hC : 0 ≤ C) (b : N → ℝ)
    (common : ∀ n x, ∑ i ∈ s n, ‖T n i x‖ ≤ b n * ‖x‖)
    (basis : ∀ u, HasSum (fun v => c u v • ψ v) (f u))
    (coeff : ∀ u v, ‖c u v‖ ≤ envelope h C v)
    (growth : ∀ v, ‖ψ v‖ ≤ K * ((freq v : ℝ) + 1) ^ h)
    (hb : Tendsto b l (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ s n, sSup (Set.range (fun u => ‖T n i (f u)‖))) l (𝓝 0) :=
  assigned_limit l s T ψ f c (envelope h C) b common basis
    (by intro v; unfold envelope; positivity) coeff (summable_tests h hC ψ growth) hb

#print axioms E07.Review.envelope
#print axioms E07.Review.test_cost
#print axioms E07.Review.summable_tests
#print axioms E07.Review.tests_total
#print axioms E07.Review.smooth_assignment
#print axioms E07.Review.smooth_assignment_limit
end E07.Review
