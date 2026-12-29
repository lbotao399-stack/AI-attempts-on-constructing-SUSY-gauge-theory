import XuGap.OriginalNativeComplexBond944
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-! Original complex beta compact Haar normalized auxiliary contour.
Finite retained roster marginal under actual held predictor; no
positivity used and no signed interacting residual removed. -/
namespace XuGap
open MeasureTheory
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
noncomputable section
variable {I J:Type*} [Fintype I] [Fintype J]

def originalComplexRosterDensity944 {K:Type*} [Fintype K] (β:ℂ) (κ:ℝ)
    (Q V:K→SU2):ℂ := ∏ k:K,originalNativeComplexDensity944 β κ (Q k) (V k)

theorem originalComplexRosterUnit944 {K:Type*} [Fintype K] (β:ℂ) (κ:ℝ) (hz:originalNativeComplexZ944 β κ≠0) (Q:K→SU2):
    (∫ V:K→SU2,originalComplexRosterDensity944 β κ Q V ∂(Measure.pi fun _ :K=>gaugeHaar))=1:=by
  letI:MeasureSpace SU2:={toMeasurableSpace:=inferInstance,volume:=gaugeHaar}
  letI:IsProbabilityMeasure (volume:Measure SU2):=by change IsProbabilityMeasure gaugeHaar;infer_instance
  change (∫ V:K→SU2,∏ b:K,originalNativeComplexDensity944 β κ (Q b) (V b))=1
  rw [integral_fintype_prod_eq_prod]
  change (∏ b:K,∫ v:SU2,originalNativeComplexDensity944 β κ (Q b) v ∂gaugeHaar)=1
  simp only [originalNativeComplexUnit944 β κ _ hz,Finset.prod_const_one]

theorem originalComplexRosterSplit944 (β:ℂ) (κ:ℝ) (Q V:I⊕J→SU2):
    originalComplexRosterDensity944 β κ Q V =
      originalComplexRosterDensity944 β κ (Q ∘ Sum.inl) (V ∘ Sum.inl) *
      originalComplexRosterDensity944 β κ (Q ∘ Sum.inr) (V ∘ Sum.inr) := by
  unfold originalComplexRosterDensity944
  rw [Fintype.prod_sum_type]
  rfl

theorem originalComplexRosterFiberRead944 (β:ℂ) (κ:ℝ) (hz:originalNativeComplexZ944 β κ≠0) (Q:I⊕J→SU2)
    (f:(I→SU2)→ℂ) (V:I→SU2) :
    (∫ W:J→SU2,
      f V*(originalComplexRosterDensity944 β κ Q (Sum.elim V W))
      ∂(Measure.pi fun _ :J=>gaugeHaar)) =
      f V*(originalComplexRosterDensity944 β κ (Q ∘ Sum.inl) V) := by
  have he (W:J→SU2):
      originalComplexRosterDensity944 β κ Q (Sum.elim V W)=
      originalComplexRosterDensity944 β κ (Q ∘ Sum.inl) V *
      originalComplexRosterDensity944 β κ (Q ∘ Sum.inr) W := by
    exact originalComplexRosterSplit944 β κ Q (Sum.elim V W)
  simp_rw [he,←mul_assoc]
  rw [integral_const_mul,originalComplexRosterUnit944 β κ hz (Q ∘ Sum.inr)]
  simp

theorem originalComplexRosterMarginal944 (β:ℂ) (κ:ℝ) (hz:originalNativeComplexZ944 β κ≠0) (Q:I⊕J→SU2)
    (f:(I→SU2)→ℂ)
    (hi:Integrable (fun V:I⊕J→SU2=>f (V ∘ Sum.inl)*(originalComplexRosterDensity944 β κ Q V))
      (Measure.pi fun _ :I⊕J=>gaugeHaar)) :
    (∫ V:I⊕J→SU2,f (V ∘ Sum.inl)*(originalComplexRosterDensity944 β κ Q V)
      ∂(Measure.pi fun _ :I⊕J=>gaugeHaar)) =
      ∫ V:I→SU2,f V*(originalComplexRosterDensity944 β κ (Q ∘ Sum.inl) V)
      ∂(Measure.pi fun _ :I=>gaugeHaar) := by
  let E:=MeasurableEquiv.sumPiEquivProdPi (fun _ :I⊕J=>SU2)
  have hMP:MeasurePreserving E.symm
      ((Measure.pi fun _ :I=>gaugeHaar).prod (Measure.pi fun _ :J=>gaugeHaar))
        (Measure.pi fun _ :I⊕J=>gaugeHaar) :=
    measurePreserving_sumPiEquivProdPi_symm (fun _=>gaugeHaar)
  let g:=fun V:I⊕J→SU2=>f (V ∘ Sum.inl)*(originalComplexRosterDensity944 β κ Q V)
  rw [←hMP.integral_comp' g]
  have hgi:Integrable (g ∘ E.symm)
      ((Measure.pi fun _ :I=>gaugeHaar).prod (Measure.pi fun _ :J=>gaugeHaar)) :=
    (hMP.integrable_comp_emb E.symm.measurableEmbedding).mpr hi
  change (∫ z:(I→SU2)×(J→SU2),(g ∘ E.symm) z
    ∂((Measure.pi fun _ :I=>gaugeHaar).prod (Measure.pi fun _ :J=>gaugeHaar)))=_
  rw [integral_prod _ hgi]
  change (∫ V:I→SU2,∫ W:J→SU2,f V*(originalComplexRosterDensity944 β κ Q (Sum.elim V W))
    ∂(Measure.pi fun _ :J=>gaugeHaar) ∂(Measure.pi fun _ :I=>gaugeHaar)) =_
  simp_rw [originalComplexRosterFiberRead944 β κ hz Q f]

theorem originalComplexRosterCommonMarginal944
    {JP:Type*} [Fintype JP] (β:ℂ) (κ:ℝ) (hz:originalNativeComplexZ944 β κ≠0)
    (QA:I⊕J→SU2) (QP:I⊕JP→SU2)
    (hQ:QA ∘ Sum.inl=QP ∘ Sum.inl)
    (f:(I→SU2)→ℂ)
    (hA:Integrable (fun V:I⊕J→SU2=>f (V ∘ Sum.inl)*(originalComplexRosterDensity944 β κ QA V))
      (Measure.pi fun _ :I⊕J=>gaugeHaar))
    (hP:Integrable (fun V:I⊕JP→SU2=>f (V ∘ Sum.inl)*(originalComplexRosterDensity944 β κ QP V))
      (Measure.pi fun _ :I⊕JP=>gaugeHaar)) :
    (∫ V:I⊕J→SU2,f (V ∘ Sum.inl)*(originalComplexRosterDensity944 β κ QA V)
      ∂(Measure.pi fun _ :I⊕J=>gaugeHaar)) =
    (∫ V:I⊕JP→SU2,f (V ∘ Sum.inl)*(originalComplexRosterDensity944 β κ QP V)
      ∂(Measure.pi fun _ :I⊕JP=>gaugeHaar)) := by
  rw [originalComplexRosterMarginal944 β κ hz QA f hA,
    originalComplexRosterMarginal944 β κ hz QP f hP,hQ]

#print axioms originalComplexRosterUnit944
#print axioms originalComplexRosterSplit944
#print axioms originalComplexRosterFiberRead944
#print axioms originalComplexRosterMarginal944
#print axioms originalComplexRosterCommonMarginal944
end
end XuGap
