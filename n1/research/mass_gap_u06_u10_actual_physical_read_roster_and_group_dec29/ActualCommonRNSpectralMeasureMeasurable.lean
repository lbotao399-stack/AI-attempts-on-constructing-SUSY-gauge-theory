import XuGap.ActualCommonRNSpectralOpenApprox
import Mathlib.MeasureTheory.Measure.GiryMonad
noncomputable section
open Set Filter MeasureTheory Topology
open scoped CompactlySupported Function
namespace XuGap
variable {Λ:Type} [MeasurableSpace Λ] (μ:Measure Λ)
 (ν:Λ→Measure FourMomentum) [∀ l,IsFiniteMeasure (ν l)]
 (hRead:∀ f:C_c(FourMomentum,ℝ),AEMeasurable (fun l=>∫ p,f p ∂ν l) μ)

include hRead in
/-- Measurability of all original compact spectral read coefficients
implies a.e. kernel measurability for every Borel spectral event.
This is a monotone-class extension, not pointwise approximation of an
arbitrary Borel function by continuous symbols. -/
theorem actualSpectralMeasure_openMeasurable (O:Set FourMomentum) (hO:IsOpen O):
    AEMeasurable (fun l=>ν l O) μ:=by
  obtain ⟨c,hPos,hMono,hSup⟩:=actualSpectralOpenApprox O hO
  have he(l:Λ):ν l O=⨆ n,ENNReal.ofReal (∫ p,c n p ∂ν l):=by
    have hmeas(n:ℕ):Measurable (fun p=>ENNReal.ofReal (c n p)):=
      ENNReal.continuous_ofReal.measurable.comp (c n).continuous.measurable
    have hm:=lintegral_iSup (μ:=ν l) hmeas hMono
    have hsup:(∫⁻ p,(⨆ n,ENNReal.ofReal (c n p)) ∂ν l)=ν l O:=by
      simp_rw [hSup]
      rw [lintegral_indicator hO.measurableSet]
      simp
    rw [hsup] at hm
    have hInt(n:ℕ):Integrable (c n:FourMomentum→ℝ) (ν l):=
      (c n).continuous.integrable_of_hasCompactSupport (c n).hasCompactSupport
    simpa only [←ofReal_integral_eq_lintegral_ofReal (hInt _) (Eventually.of_forall (hPos _))] using hm
  simp_rw [he]
  exact AEMeasurable.iSup (fun n=>ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hRead (c n)))

include hRead in
theorem actualSpectralMeasure_borelMeasurable (A:Set FourMomentum) (hA:MeasurableSet A):
    AEMeasurable (fun l=>ν l A) μ:=by
  induction A,hA using MeasurableSet.induction_on_open with
  | isOpen U hU=>exact actualSpectralMeasure_openMeasurable μ ν hRead U hU
  | compl U hU ih=>
    simp only [measure_compl hU (measure_ne_top _ _)]
    exact (actualSpectralMeasure_openMeasurable μ ν hRead univ isOpen_univ).sub ih
  | iUnion f hd hfm ih =>
    simp only [measure_iUnion hd hfm]
    exact AEMeasurable.ennreal_tsum ih
#print axioms XuGap.actualSpectralMeasure_openMeasurable
#print axioms XuGap.actualSpectralMeasure_borelMeasurable
end XuGap
