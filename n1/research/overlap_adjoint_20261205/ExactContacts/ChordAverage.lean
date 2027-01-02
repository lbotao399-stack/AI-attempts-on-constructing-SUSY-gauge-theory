import ExactContacts.ChordSwap

/-!
# The small-ball average in both orders of integration
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
variable {u v : SU2} {t : ℝ}
open MeasureTheory XuGap.MagneticGrid XuGap.ActualU1GaugeContinuityU01
open Marked
variable {n : ℕ} {r ε : ℝ} {V U W : Config n}

attribute [local instance] linkProb

variable (V : Config n) {f : Config n → ℝ} (c : Continuous f) (p : ∀ U, 0 ≤ f U)
  (h : t ∈ Icc (1/4:ℝ) 1) (e : r ≤ 1/4)

include c p h e in
theorem upper_average {k : ℕ} (l : 0 < k) (u : (k:ℝ)⁻¹ ≤ r) :
    ∫ U in patch 1 r, ∫ W, kernel V t (k:ℝ)⁻¹ f U W ∂linkMeasure n ∂linkMeasure n ≤
      (distortion * linkFraction (k:ℝ)⁻¹)^(4*n^4) *
        ∫ W in patch V (4*r), f W ∂linkMeasure n := by
  have a := kernel_finite V t (k:ℝ)⁻¹ f c r
  have z := c.integrable_of_hasCompactSupport (μ:=linkMeasure n) (HasCompactSupport.of_compactSpace _)
  rw [integral_integral_swap a,← integral_const_mul,←integral_indicator (patch_measurable _ _)]
  refine integral_mono a.integral_prod_right ((z.const_mul _).indicator (patch_measurable _ _)) ?_
  intro W
  simp only [kernel_right,indicator_mul_left]
  exact mul_le_mul_of_nonneg_right (source_bound V W h e l u) (p W)

include c in
theorem lower_average (t : ℝ) (r : ℝ)
    {d : ℝ} (b : ∀ V U : Config n, U ∈ patch V d → f V - ε ≤ f U) :
    linkFraction d ^ (4*n^4) *
      (∫ U in patch 1 r, f (transport V t U) - ε ∂linkMeasure n) ≤
      ∫ U in patch 1 r, ∫ W, kernel V t d f U W ∂linkMeasure n ∂linkMeasure n := by
  have a := kernel_finite V t d f c r
  have z := c.integrable_of_hasCompactSupport (μ:=linkMeasure n) (HasCompactSupport.of_compactSpace _)
  have j := bounded_comp f c (transport V t) (transport_measurable _ _)
  rw [←integral_const_mul]
  refine integral_mono (((j.sub (integrable_const ε)).const_mul _).integrableOn) a.integral_prod_left ?_
  intro U
  simp only [kernel_left]
  have w := setIntegral_mono_on (μ:=linkMeasure n)
    (integrable_const (f (transport V t U) - ε)).integrableOn z.integrableOn
    (patch_measurable (transport V t U) d) (b _)
  rwa [setIntegral_const,smul_eq_mul,patch_count] at w

end ExactContacts.Radial
