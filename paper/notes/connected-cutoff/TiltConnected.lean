import TiltDerivative
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # The exact connected derivative for a normalized marked integral

The perturbed numerator and the vacuum need not have a pointwise
quotient. Only the integrated vacuum appears in denominators.
-/
namespace Paper.Reflection
open MeasureTheory Filter
noncomputable section
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) (S : X → ℝ) (f v : X → ℂ)

/-- Insertion of the real function a in the normalized f reading. -/
def tiltConnected (a : X → ℝ) (t : ℝ) : ℂ :=
  (tiltedIntegral μ S (fun x => a x • f x) t * tiltedIntegral μ S v t -
    tiltedIntegral μ S f t * tiltedIntegral μ S (fun x => a x • v x) t) /
      (tiltedIntegral μ S v t)^2

variable {μ S f v} (hs : Continuous S) (hf : Integrable f μ) (hv : Integrable v μ)
    (hz : ∀ t, tiltedIntegral μ S v t ≠ 0)
include hs hf hv

theorem tiltCentered_constant {a : X → ℝ} (ha : Continuous a) (c : ℝ) (t : ℝ) :
    tiltConnected μ S f v (fun x => a x - c) t = tiltConnected μ S f v a t := by
  have he (g : X → ℂ) (hg : Integrable g μ) :
      tiltedIntegral μ S (fun x => (a x - c) • g x) t =
        tiltedIntegral μ S (fun x => a x • g x) t - c • tiltedIntegral μ S g t := by
    unfold tiltedIntegral
    erw [← integral_smul,← integral_sub (tilted_integrable hs (continuous_mul_integrable ha hg) t)
      ((tilted_integrable hs hg t).smul c)]
    apply integral_congr_ae
    filter_upwards with x
    rw [sub_smul,smul_sub,Pi.smul_apply,smul_comm c]
  rw [tiltConnected,tiltConnected,he f hf,he v hv,Complex.real_smul,Complex.real_smul]
  ring

include hz
theorem tiltConnected_continuous {a : X → ℝ} (ha : Continuous a) :
    Continuous (tiltConnected μ S f v a) :=
  (((tiltedIntegral_continuous hs (continuous_mul_integrable ha hf)).mul
    (tiltedIntegral_continuous hs hv)).sub ((tiltedIntegral_continuous hs hf).mul
    (tiltedIntegral_continuous hs (continuous_mul_integrable ha hv)))).div
    ((tiltedIntegral_continuous hs hv).pow 2) (fun t => pow_ne_zero 2 (hz t))

variable {ι : Type*} (s : Finset ι) (A : ι → X → ℝ) (ha : ∀ i, Continuous (A i))
    (he : ∀ x, S x = ∑ i ∈ s, A i x)
include ha he

theorem tiltConnected_deriv (t : ℝ) :
    HasDerivAt (fun t => tiltedIntegral μ S f t / tiltedIntegral μ S v t)
      (∑ i ∈ s, tiltConnected μ S f v (A i) t) t := by
  have h := (tiltedIntegral_sum_deriv hs hf s A ha he t).div
    (tiltedIntegral_sum_deriv hs hv s A ha he t) (hz t)
  simpa only [Pi.div_apply,tiltConnected,Finset.sum_mul,Finset.mul_sum,
    Finset.sum_sub_distrib,← Finset.sum_div] using! h

theorem tiltConnected_integral :
    (∫ t in (0:ℝ)..1, ∑ i ∈ s, tiltConnected μ S f v (A i) t) =
      tiltedIntegral μ S f 1 / tiltedIntegral μ S v 1 - (∫ x, f x ∂μ) / (∫ x, v x ∂μ) := by
  have hc : Continuous fun t => ∑ i ∈ s, tiltConnected μ S f v (A i) t :=
    continuous_finsetSum _ fun i _ => tiltConnected_continuous hs hf hv hz (ha i)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => tiltConnected_deriv hs hf hv hz s A ha he t) (hc.intervalIntegrable _ _),
    tiltedIntegral_zero,tiltedIntegral_zero]

theorem tiltConnected_bound {B : ℝ}
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i ∈ s, ‖tiltConnected μ S f v (A i) t‖ ≤ B) :
    ‖tiltedIntegral μ S f 1 / tiltedIntegral μ S v 1 -
      (∫ x, f x ∂μ) / (∫ x, v x ∂μ)‖ ≤ s.card * B := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun t => tiltedIntegral μ S f t / tiltedIntegral μ S v t)
    (f':=fun t => ∑ i ∈ s, tiltConnected μ S f v (A i) t)
    (C:=(s.card : ℝ) * B)
    (fun t _ => (tiltConnected_deriv hs hf hv hz s A ha he t).hasDerivWithinAt)
    (fun t ht => (norm_sum_le _ _).trans (by
      simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (hb t ht)))
    (convex_Icc (0:ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [tiltedIntegral_zero,sub_zero,norm_one,mul_one] using h

end
end Paper.Reflection
