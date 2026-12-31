import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-! Compact normalized approximations of a point and domination of the
averaged amplitude. No bound on bump height is needed, only positivity
and integral one. -/
noncomputable section
open MeasureTheory Set Filter
namespace FreeApproxIdentityLite
open scoped Topology
variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
variable {μ : Measure X}

theorem average_error (g : X → ℂ) (w : X → ℝ) (x₀ : X) (ε : ℝ) (hε : 0 ≤ ε)
    (hw : ∀ x, 0 ≤ w x) (hi : Integrable w μ) (hw1 : ∫ x, w x ∂μ = 1)
    (hg : Integrable (fun x => w x • g x) μ)
    (hnear : ∀ x, w x ≠ 0 → ‖g x - g x₀‖ ≤ ε) :
    ‖(∫ x, w x • g x ∂μ) - g x₀‖ ≤ ε := by
  have hz : (∫ x, w x • g x₀ ∂μ) = g x₀ := by
    rw [integral_smul_const, hw1, one_smul]
  have hdiff : (∫ x, w x • g x ∂μ) - g x₀ =
      ∫ x, w x • (g x - g x₀) ∂μ := by
    calc
      _ = (∫ x, w x • g x ∂μ) - (∫ x, w x • g x₀ ∂μ) :=
        congrArg (fun z => (∫ x, w x • g x ∂μ) - z) hz.symm
      _ = ∫ x, (w x • g x - w x • g x₀) ∂μ :=
        (integral_sub hg (hi.smul_const _)).symm
      _ = _ := by simp_rw [smul_sub]
  rw [hdiff]
  have hdom : ∀ᵐ x ∂μ, ‖w x • (g x - g x₀)‖ ≤ ε * w x :=
    Eventually.of_forall fun x => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw x)]
      by_cases h : w x = 0
      · simp [h]
      · calc
          _ ≤ w x * ε := mul_le_mul_of_nonneg_left (hnear x h) (hw x)
          _ = _ := mul_comm _ _
  calc
    _ ≤ ∫ x, ε * w x ∂μ := norm_integral_le_of_norm_le (hi.const_mul ε) hdom
    _ = ε := by rw [integral_const_mul, hw1, mul_one]

theorem average_bound (g : X → ℂ) (w : X → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ x, 0 ≤ w x) (hi : Integrable w μ) (hw1 : ∫ x, w x ∂μ = 1)
    (hnear : ∀ x, w x ≠ 0 → ‖g x‖ ≤ B) :
    ‖∫ x, w x • g x ∂μ‖ ≤ B := by
  have hdom : ∀ᵐ x ∂μ, ‖w x • g x‖ ≤ B * w x :=
    Eventually.of_forall fun x => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw x)]
      by_cases h : w x = 0
      · simp [h]
      · calc
          _ ≤ w x * B := mul_le_mul_of_nonneg_left (hnear x h) (hw x)
          _ = _ := mul_comm _ _
  calc
    _ ≤ ∫ x, B * w x ∂μ := norm_integral_le_of_norm_le (hi.const_mul B) hdom
    _ = B := by rw [integral_const_mul, hw1, mul_one]

theorem average_tendsto (g : X → ℂ) (w : ℕ → X → ℝ) (x₀ : X)
    (hc : ContinuousAt g x₀)
    (hw : ∀ n x, 0 ≤ w n x) (hi : ∀ n, Integrable (w n) μ)
    (hw1 : ∀ n, ∫ x, w n x ∂μ = 1)
    (hg : ∀ n, Integrable (fun x => w n x • g x) μ)
    (hs : ∀ δ > 0, ∀ᶠ n in atTop, ∀ x, w n x ≠ 0 → dist x x₀ < δ) :
    Tendsto (fun n => ∫ x, w n x • g x ∂μ) atTop (𝓝 (g x₀)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hc (ε/2) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hs δ hδ)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (average_error g (w n) x₀ (ε/2) (by positivity)
    (hw n) (hi n) (hw1 n) (hg n) (fun x hx => by
      exact le_of_lt (by simpa [dist_eq_norm] using hnear (hN n hn x hx)))) (by linarith)

#print axioms FreeApproxIdentityLite.average_error
#print axioms FreeApproxIdentityLite.average_bound
#print axioms FreeApproxIdentityLite.average_tendsto
end FreeApproxIdentityLite
