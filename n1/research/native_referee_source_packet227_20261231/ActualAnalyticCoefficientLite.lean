import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The countable Taylor-coefficient compactness and series convergence
needed in the actual fixed-history analytic extension. All coefficients
are scaled by a fixed interior radius ρ (the Cauchy bound is then one
fixed bound). No assumption of convergence of the unbounded bare b. -/
noncomputable section
namespace ActualAnalyticCoefficientLite
open Filter Topology Set

/-- One strict subsequence for every coefficient of every counted
analytic function. Tychonoff with countable first-countable factors
is sequentially compact; no repeated point-specific selection. -/
theorem common_coefficients {ι : Type*} [Countable ι]
    (a : ℕ → ι → ℂ) (M : ι → ℝ)
    (h : ∀ N t, ‖a N t‖ ≤ M t) :
    ∃ b : ι → ℂ, ∃ j : ℕ → ℕ, StrictMono j ∧
      (∀ t, ‖b t‖ ≤ M t) ∧
      ∀ t, Tendsto (fun N => a (j N) t) atTop (𝓝 (b t)) := by
  let K : Set (ι → ℂ) := { x | ∀ t, x t ∈ Metric.closedBall 0 (M t) }
  have hK : IsCompact K := isCompact_pi_infinite (fun t => isCompact_closedBall _ _)
  have hm : ∀ N, a N ∈ K := by
    intro N t
    simpa [Metric.mem_closedBall, dist_zero_right] using h N t
  obtain ⟨b, hb, j, hj, hl⟩ := hK.tendsto_subseq hm
  refine ⟨b,j,hj,?_,?_⟩
  · intro t
    simpa [Metric.mem_closedBall, dist_zero_right] using hb t
  · intro t
    exact (tendsto_pi_nhds.mp hl) t

def power (b : ℕ → ℂ) (z : ℂ) : ℂ := ∑' m, b m * z^m

def derivativeSeries (b : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' m : ℕ, ((m+1 : ℕ) : ℂ) * b (m+1) * z^m

theorem geometric_bound {M q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) :
    Summable (fun m : ℕ => M * q^m) :=
  (summable_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs,abs_of_nonneg hq0] : ‖q‖ < 1)).mul_left M

theorem derivative_bound {M q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) :
    Summable (fun m : ℕ => M * (m+1:ℝ) * q^m) := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg hq0]
  have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have h₀ := summable_geometric_of_norm_lt_one hnorm
  convert (h₁.add h₀).mul_left M using 1
  funext m
  ring

private theorem bound_power {b : ℕ → ℂ} {M q : ℝ} {z : ℂ}
    (hM : 0 ≤ M) (hq : 0 ≤ q) (hb : ∀ m, ‖b m‖ ≤ M) (hz : ‖z‖ ≤ q)
    (m : ℕ) : ‖b m * z^m‖ ≤ M * q^m := by
  rw [norm_mul,norm_pow]
  exact mul_le_mul (hb m) (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) hM

private theorem bound_derivative {b : ℕ → ℂ} {M q : ℝ} {z : ℂ}
    (hM : 0 ≤ M) (hq : 0 ≤ q) (hb : ∀ m, ‖b m‖ ≤ M) (hz : ‖z‖ ≤ q)
    (m : ℕ) : ‖((m+1:ℕ):ℂ) * b (m+1) * z^m‖ ≤ M * (m+1:ℝ) * q^m := by
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast,Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ ((m+1:ℝ)*M)*q^m :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hb (m+1)) (by positivity))
        (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by positivity)
    _ = _ := by ring

theorem power_limit (a : ℕ → ℕ → ℂ) (b : ℕ → ℂ) {M q : ℝ} {z : ℂ}
    (hM : 0 ≤ M) (hq0 : 0 ≤ q) (hq : q < 1) (hz : ‖z‖ ≤ q)
    (ha : ∀ N m, ‖a N m‖ ≤ M)
    (hl : ∀ m, Tendsto (fun N => a N m) atTop (𝓝 (b m))) :
    Tendsto (fun N => power (a N) z) atTop (𝓝 (power b z)) :=
  tendsto_tsum_of_dominated_convergence (geometric_bound (M := M) hq0 hq)
    (fun m => (hl m).mul tendsto_const_nhds)
    (Eventually.of_forall fun N m => bound_power hM hq0 (ha N) hz m)

theorem derivative_limit (a : ℕ → ℕ → ℂ) (b : ℕ → ℂ) {M q : ℝ} {z : ℂ}
    (hM : 0 ≤ M) (hq0 : 0 ≤ q) (hq : q < 1) (hz : ‖z‖ ≤ q)
    (ha : ∀ N m, ‖a N m‖ ≤ M)
    (hl : ∀ m, Tendsto (fun N => a N m) atTop (𝓝 (b m))) :
    Tendsto (fun N => derivativeSeries (a N) z) atTop (𝓝 (derivativeSeries b z)) :=
  tendsto_tsum_of_dominated_convergence (derivative_bound (M := M) hq0 hq)
    (fun m => ((tendsto_const_nhds.mul (hl (m+1)))).mul tendsto_const_nhds)
    (Eventually.of_forall fun N m => bound_derivative hM hq0 (ha N) hz m)

theorem power_continuousOn (b : ℕ → ℂ) {M q : ℝ}
    (hM : 0 ≤ M) (hq0 : 0 ≤ q) (hq : q < 1) (hb : ∀ m, ‖b m‖ ≤ M) :
    ContinuousOn (power b) { z : ℂ | ‖z‖ ≤ q } :=
  continuousOn_tsum (fun m => (continuous_const.mul (continuous_id.pow m)).continuousOn)
    (geometric_bound (M := M) hq0 hq)
    (fun m z hz => bound_power hM hq0 hb hz m)

theorem derivative_continuousOn (b : ℕ → ℂ) {M q : ℝ}
    (hM : 0 ≤ M) (hq0 : 0 ≤ q) (hq : q < 1) (hb : ∀ m, ‖b m‖ ≤ M) :
    ContinuousOn (derivativeSeries b) { z : ℂ | ‖z‖ ≤ q } :=
  continuousOn_tsum (fun m => (continuous_const.mul (continuous_id.pow m)).continuousOn)
    (derivative_bound (M := M) hq0 hq)
    (fun m z hz => bound_derivative hM hq0 hb hz m)

end ActualAnalyticCoefficientLite

#print axioms ActualAnalyticCoefficientLite.common_coefficients
#print axioms ActualAnalyticCoefficientLite.geometric_bound
#print axioms ActualAnalyticCoefficientLite.derivative_bound
#print axioms ActualAnalyticCoefficientLite.power_limit
#print axioms ActualAnalyticCoefficientLite.derivative_limit
#print axioms ActualAnalyticCoefficientLite.power_continuousOn
#print axioms ActualAnalyticCoefficientLite.derivative_continuousOn
