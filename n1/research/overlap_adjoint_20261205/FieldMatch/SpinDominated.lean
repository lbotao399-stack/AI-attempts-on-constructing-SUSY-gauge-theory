import SpinTangent

/-! # A uniform integrable bound under the spin average -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}

set_option maxHeartbeats 400000
open Metric Compose Matrix UniformGradient
open scoped MatrixGroups ContDiff
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
open scoped Pointwise
variable {J : JointSpectrum H} {d e : ℝ} {x y : H}
    {T : SL2 → H ≃ₗᵢ[ℂ] H} {f : SpinGrid → ℝ} {c : ℝ → SL2}



theorem spinPathSlope_zero (f : SpinGrid → ℝ) (c : ℝ → SL2) {t : ℝ} {g : SL2}
    (ht : t ∈ Icc (-1:ℝ) 1)
    (h : g ∉ (c '' Icc (-1:ℝ) 1) * (spinGrid ⁻¹' tsupport f)) :
    spinPathSlope f c t g = 0 := by
  have k : fderiv ℝ f (spinGrid ((c t)⁻¹ * g)) = 0 := by
    by_contra n
    apply h
    exact ⟨c t,⟨t,ht,rfl⟩,(c t)⁻¹ * g,tsupport_fderiv_subset ℝ (subset_closure n),
      mul_inv_cancel_left _ _⟩
  rw [spinPathSlope,k]
  rfl

omit [CompleteSpace H] in
theorem spinPath_bound (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hc : Continuous c) (hp : ContDiff ℝ 1 (spinPath c))
    (strong : ∀ v, Continuous (fun h => T h v)) (v : H) :
    ∃ b : SL2 → ℝ, Integrable b (Measure.haar : Measure SL2) ∧
      ∀ g, ∀ t ∈ ball (0:ℝ) 1, ‖spinPathSlope f c t g • T g v‖ ≤ b g := by
  let s := (c '' Icc (-1:ℝ) 1) * (spinGrid ⁻¹' tsupport f)
  have k : IsCompact s := (isCompact_Icc.image hc).mul (spinGrid_precompact hk)
  have l : Continuous (fun z : ℝ × SL2 => spinPathSlope f c z.1 z.2 • T z.2 v) :=
    (spinPathSlope_cont hf hc hp).smul ((strong v).comp continuous_snd)
  obtain ⟨r,hr⟩ := ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod k).exists_bound_of_continuousOn
    l.continuousOn
  refine ⟨s.indicator (fun _ => r),IntegrableOn.integrable_indicator
    (integrableOn_const.mpr (Or.inr k.measure_lt_top)) k.measurableSet,?_⟩
  intro g t ht
  have hi : t ∈ Icc (-1:ℝ) 1 := by
    rw [Real.ball_eq_Ioo] at ht
    simpa using Ioo_subset_Icc_self ht
  by_cases h : g ∈ s
  · rw [indicator_of_mem h]
    exact hr (t,g) ⟨hi,h⟩
  rw [indicator_of_not_mem h,spinPathSlope_zero f c hi h,zero_smul,norm_zero]

#print axioms XuGap.EnergyUnits.spinPathSlope_zero
#print axioms XuGap.EnergyUnits.spinPath_bound

end EnergyUnits
end XuGap
