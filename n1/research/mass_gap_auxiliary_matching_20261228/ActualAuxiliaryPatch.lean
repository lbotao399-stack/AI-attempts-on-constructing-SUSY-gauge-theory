import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
namespace XuGap.ActualAuxiliaryPatch
noncomputable section
open MeasureTheory Filter ENNReal

/-- Actual compensated marginal lower from one positive Haar patch.
The two source and vacuum patches below may be entirely different. -/
theorem positive_patch_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω→ℝ) (s : Set Ω)
    (hs : MeasurableSet s) (hfi : Integrable f μ)
    (hnonneg : ∀ᵐ x ∂μ, 0≤f x) (c : ℝ)
    (hpatch : ∀ x∈s,c≤f x) :
    c*(μ s).toReal≤∫ x,f x ∂μ := by
  have hi : Integrable (s.indicator (fun _=>c)) μ :=
    (integrable_const c).indicator hs
  have hm : s.indicator (fun _=>c) ≤ᵐ[μ] f := by
    filter_upwards [hnonneg] with x hx
    by_cases h : x∈s
    · simpa [Set.indicator_of_mem h] using hpatch x h
    · simpa [Set.indicator_of_not_mem h] using hx
  have h := integral_mono_ae hi hfi hm
  rw [integral_indicator hs,integral_const] at h
  simpa [smul_eq_mul,mul_comm] using h

/-- Pair(4) finite terminal law: both compensated marginals are globally
nonnegative, but only the vacuum lower is on the flat patch. The
charged reference patch supplies solely the marked numerator. The
upper majorant is the same actual absolute terminal density bound. -/
theorem actual_compensated_pair_patches {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (vac marked majorant : Ω→ℝ)
    (sFlat sMag : Set Ω) (hsF:MeasurableSet sFlat) (hsM:MeasurableSet sMag)
    (hv:Integrable vac μ) (hm:Integrable marked μ) (hM:Integrable majorant μ)
    (hv0:∀ᵐ x ∂μ,0≤vac x) (hm0:∀ᵐ x ∂μ,0≤marked x)
    (c d C : ℝ) (hc:0<c) (hd:0<d)
    (hF:∀ x∈sFlat,c≤vac x) (hMag:∀ x∈sMag,d≤marked x)
    (hupper:vac≤ᵐ[μ]majorant) (hC:(∫ x,majorant x ∂μ)≤C)
    (hsFpos:0<(μ sFlat).toReal) (hsMpos:0<(μ sMag).toReal) :
    0 < (∫ x,vac x ∂μ) ∧
    c*(μ sFlat).toReal≤(∫ x,vac x ∂μ) ∧
    (∫ x,vac x ∂μ)≤C ∧
    d*(μ sMag).toReal≤(∫ x,marked x ∂μ) ∧
    d*(μ sMag).toReal/C≤(∫ x,marked x ∂μ)/(∫ x,vac x ∂μ) := by
  have hvL := positive_patch_integral μ vac sFlat hsF hv hv0 c hF
  have hmL := positive_patch_integral μ marked sMag hsM hm hm0 d hMag
  have hvpos : 0<(∫ x,vac x ∂μ) := (mul_pos hc hsFpos).trans_le hvL
  have hvU : (∫ x,vac x ∂μ)≤C := (integral_mono_ae hv hM hupper).trans hC
  have hCpos := hvpos.trans_le hvU
  refine ⟨hvpos,hvL,hvU,hmL,?_⟩
  apply (div_le_div_iff₀ hCpos hvpos).2
  exact (mul_le_mul_of_nonneg_left hvU (mul_nonneg hd.le hsMpos.le)).trans
    (mul_le_mul_of_nonneg_right hmL hCpos.le)

/-- Nonempty open terminal link patches have positive finite Haar
measure; no shared vacuum overlap is needed. -/
theorem finite_open_patch_positive {Ω:Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (μ:Measure Ω) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (s:Set Ω) (hs:IsOpen s) (hne:s.Nonempty) :
    0<(μ s).toReal :=
  ENNReal.toReal_pos (hs.measure_pos μ hne).ne' (measure_ne_top μ s)

theorem actual_compensated_pair_open_patches {Ω:Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ:Measure Ω)
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (vac marked majorant:Ω→ℝ) (sFlat sMag:Set Ω)
    (hsF:IsOpen sFlat) (hsM:IsOpen sMag) (hneF:sFlat.Nonempty) (hneM:sMag.Nonempty)
    (hv:Integrable vac μ) (hm:Integrable marked μ) (hM:Integrable majorant μ)
    (hv0:∀ᵐ x ∂μ,0≤vac x) (hm0:∀ᵐ x ∂μ,0≤marked x)
    (c d C:ℝ) (hc:0<c) (hd:0<d)
    (hF:∀ x∈sFlat,c≤vac x) (hMag:∀ x∈sMag,d≤marked x)
    (hupper:vac≤ᵐ[μ]majorant) (hC:(∫ x,majorant x ∂μ)≤C) :
    0 < (∫ x,vac x ∂μ) ∧
    c*(μ sFlat).toReal≤(∫ x,vac x ∂μ) ∧
    (∫ x,vac x ∂μ)≤C ∧
    d*(μ sMag).toReal≤(∫ x,marked x ∂μ) ∧
    d*(μ sMag).toReal/C≤(∫ x,marked x ∂μ)/(∫ x,vac x ∂μ) :=
  actual_compensated_pair_patches μ vac marked majorant sFlat sMag hsF.measurableSet
    hsM.measurableSet hv hm hM hv0 hm0 c d C hc hd hF hMag hupper hC
    (finite_open_patch_positive μ sFlat hsF hneF) (finite_open_patch_positive μ sMag hsM hneM)

end
end XuGap.ActualAuxiliaryPatch
#print axioms XuGap.ActualAuxiliaryPatch.positive_patch_integral
#print axioms XuGap.ActualAuxiliaryPatch.actual_compensated_pair_patches

#print axioms XuGap.ActualAuxiliaryPatch.finite_open_patch_positive
#print axioms XuGap.ActualAuxiliaryPatch.actual_compensated_pair_open_patches
