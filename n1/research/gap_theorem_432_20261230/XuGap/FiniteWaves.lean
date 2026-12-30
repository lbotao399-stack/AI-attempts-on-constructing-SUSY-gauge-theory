import Mathlib

/-!
# Testing bounded plane wave approximations to a compressed orbit

Use finite spectral sums with a uniform bound on the orbit.
No bound on the sum of the absolute values of the coefficients
is required.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {κ Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

structure FiniteWaves (κ Y : Type*) where
  size : ℕ → ℕ
  freq : ℕ → ℕ → κ
  coeff : ℕ → ℕ → Y

def FiniteWaves.eval (W : FiniteWaves κ Y) (n : ℕ) (φ : κ → ℂ) : Y :=
  ∑ i ∈ Finset.range (W.size n), φ (W.freq n i) • W.coeff n i

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} {M : ℝ} (W : FiniteWaves κ Y)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem FiniteWaves.eval_cont {φ : X → κ → ℂ}
    (h : ∀ k, Continuous fun x => φ x k) (n : ℕ) :
    Continuous fun x => W.eval n (φ x) :=
  continuous_finsetSum _ fun _ _ => (h _).smul continuous_const

theorem bounded_integral_limit [CompleteSpace Y] {f : X → ℂ} (hf : Integrable f μ)
    {A : ℕ → X → Y} {B : X → Y} (hc : ∀ n, Continuous (A n))
    (hb : ∀ n x, ‖A n x‖ ≤ M)
    (hl : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (B x))) :
    Tendsto (fun n => ∫ x, f x • A n x ∂μ) atTop (𝓝 (∫ x, f x • B x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * M)
  · exact fun n => hf.aestronglyMeasurable.smul (hc n).aestronglyMeasurable
  · exact hf.norm.mul_const M
  · exact fun n => Eventually.of_forall fun x => (norm_smul _ _).trans_le
      (mul_le_mul_of_nonneg_left (hb n x) (norm_nonneg _))
  · exact Eventually.of_forall fun x => tendsto_const_nhds.smul (hl x)

theorem FiniteWaves.test [CompleteSpace Y] {f : X → ℂ} (hf : Integrable f μ)
    {φ : X → κ → ℂ} (hc : ∀ k, Continuous fun x => φ x k)
    (hi : ∀ k, Integrable (fun x => f x * φ x k) μ)
    (hb : ∀ n x, ‖W.eval n (φ x)‖ ≤ M) {A : X → Y}
    (hl : ∀ x, Tendsto (fun n => W.eval n (φ x)) atTop (𝓝 (A x))) :
    Tendsto (fun n => W.eval n (fun k => ∫ x, f x * φ x k ∂μ))
      atTop (𝓝 (∫ x, f x • A x ∂μ)) := by
  refine (bounded_integral_limit hf (W.eval_cont hc) hb hl).congr' ?_
  filter_upwards with n
  simp only [FiniteWaves.eval, Finset.smul_sum,smul_smul]
  rw [integral_finsetSum _ (fun i _ => (hi _).smul_const _)]
  simp only [integral_smul_const]

omit [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem FiniteWaves.test_bound [CompleteSpace Y] {f : X → ℂ} (hf : Integrable f μ)
    {φ : X → κ → ℂ} (hi : ∀ k, Integrable (fun x => f x * φ x k) μ)
    (hb : ∀ n x, ‖W.eval n (φ x)‖ ≤ M) (n : ℕ) :
    ‖W.eval n (fun k => ∫ x, f x * φ x k ∂μ)‖ ≤ (∫ x, ‖f x‖ ∂μ) * M := by
  have he : W.eval n (fun k => ∫ x, f x * φ x k ∂μ) = ∫ x, f x • W.eval n (φ x) ∂μ := by
    simp only [FiniteWaves.eval, Finset.smul_sum,smul_smul]
    rw [integral_finsetSum _ (fun i _ => (hi _).smul_const _)]
    simp only [integral_smul_const]
  rw [he,← integral_mul_const]
  exact norm_integral_le_of_norm_le (hf.norm.mul_const M) (Eventually.of_forall fun x =>
    (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left (hb n x) (norm_nonneg _)))

omit [SecondCountableTopology X] in
theorem phase_times {f : X → ℂ} (hf : Integrable f μ) {φ : X → ℂ}
    (hc : Continuous φ) (h : ∀ x, ‖φ x‖ = 1) :
    Integrable (fun x => f x * φ x) μ :=
  hf.norm.mono' (hf.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    (Eventually.of_forall fun x => by rw [norm_mul, h, mul_one])

end XuGap
