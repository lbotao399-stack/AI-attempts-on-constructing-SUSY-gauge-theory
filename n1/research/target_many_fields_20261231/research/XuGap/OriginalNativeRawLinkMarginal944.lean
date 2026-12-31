import XuGap.OriginalNativeBondTagsMeas944
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-! One actual raw chronological block: retain a prescribed finite
physical link roster and integrate omitted links with the same held
predictor. This is a true marginal under original native positive
Haar auxiliary probability, not a signed interacting partition. -/
namespace XuGap
open MeasureTheory
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
noncomputable section
variable {I J:Type*} [Fintype I] [Fintype J]

def originalRawRosterDensity944 {K:Type*} [Fintype K] (y:ℝ)
    (Q V:K→SU2):ℝ := ∏ k:K,originalNativeBondDensity944 y (Q k) (V k)

theorem originalRawRosterUnit944 {K:Type*} [Fintype K] (y:ℝ) (hy:0≤y) (Q:K→SU2):
    (∫ V:K→SU2,originalRawRosterDensity944 y Q V ∂(Measure.pi fun _ :K=>gaugeHaar))=1:=by
  letI:MeasureSpace SU2:={toMeasurableSpace:=inferInstance,volume:=gaugeHaar}
  letI:IsProbabilityMeasure (volume:Measure SU2):=by change IsProbabilityMeasure gaugeHaar;infer_instance
  unfold originalRawRosterDensity944
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun b v => originalNativeBondDensity944 y (Q b) v)]
  change (∏ b:K,∫ v:SU2,originalNativeBondDensity944 y (Q b) v ∂gaugeHaar)=1
  simp only [originalNativeBondUnit944 y hy,Finset.prod_const_one]

theorem originalRawRosterSplit944 (y:ℝ) (Q V:I⊕J→SU2):
    originalRawRosterDensity944 y Q V =
      originalRawRosterDensity944 y (Q ∘ Sum.inl) (V ∘ Sum.inl) *
      originalRawRosterDensity944 y (Q ∘ Sum.inr) (V ∘ Sum.inr) := by
  unfold originalRawRosterDensity944
  rw [Fintype.prod_sum_type]
  rfl

theorem originalRawRosterFiberRead944 (y:ℝ) (hy:0≤y) (Q:I⊕J→SU2)
    (f:(I→SU2)→ℂ) (V:I→SU2) :
    (∫ W:J→SU2,
      f V*(originalRawRosterDensity944 y Q (Sum.elim V W):ℂ)
      ∂(Measure.pi fun _ :J=>gaugeHaar)) =
      f V*(originalRawRosterDensity944 y (Q ∘ Sum.inl) V:ℂ) := by
  have he (W:J→SU2):
      originalRawRosterDensity944 y Q (Sum.elim V W)=
      originalRawRosterDensity944 y (Q ∘ Sum.inl) V *
      originalRawRosterDensity944 y (Q ∘ Sum.inr) W := by
    exact originalRawRosterSplit944 y Q (Sum.elim V W)
  simp_rw [he,Complex.ofReal_mul,←mul_assoc]
  rw [integral_const_mul,integral_complex_ofReal,originalRawRosterUnit944 y hy (Q ∘ Sum.inr)]
  simp

theorem originalRawRosterMarginal944 (y:ℝ) (hy:0≤y) (Q:I⊕J→SU2)
    (f:(I→SU2)→ℂ)
    (hi:Integrable (fun V:I⊕J→SU2=>f (V ∘ Sum.inl)*(originalRawRosterDensity944 y Q V:ℂ))
      (Measure.pi fun _ :I⊕J=>gaugeHaar)) :
    (∫ V:I⊕J→SU2,f (V ∘ Sum.inl)*(originalRawRosterDensity944 y Q V:ℂ)
      ∂(Measure.pi fun _ :I⊕J=>gaugeHaar)) =
      ∫ V:I→SU2,f V*(originalRawRosterDensity944 y (Q ∘ Sum.inl) V:ℂ)
      ∂(Measure.pi fun _ :I=>gaugeHaar) := by
  let E:=MeasurableEquiv.sumPiEquivProdPi (fun _ :I⊕J=>SU2)
  have hMP:MeasurePreserving E.symm
      ((Measure.pi fun _ :I=>gaugeHaar).prod (Measure.pi fun _ :J=>gaugeHaar))
        (Measure.pi fun _ :I⊕J=>gaugeHaar) :=
    measurePreserving_sumPiEquivProdPi_symm (fun _=>gaugeHaar)
  let g:=fun V:I⊕J→SU2=>f (V ∘ Sum.inl)*(originalRawRosterDensity944 y Q V:ℂ)
  rw [←hMP.integral_comp' g]
  have hgi:Integrable (g ∘ E.symm)
      ((Measure.pi fun _ :I=>gaugeHaar).prod (Measure.pi fun _ :J=>gaugeHaar)) :=
    (hMP.integrable_comp_emb E.symm.measurableEmbedding).mpr hi
  change (∫ z:(I→SU2)×(J→SU2),(g ∘ E.symm) z
    ∂((Measure.pi fun _ :I=>gaugeHaar).prod (Measure.pi fun _ :J=>gaugeHaar)))=_
  rw [integral_prod _ hgi]
  change (∫ V:I→SU2,∫ W:J→SU2,f V*(originalRawRosterDensity944 y Q (Sum.elim V W):ℂ)
    ∂(Measure.pi fun _ :J=>gaugeHaar) ∂(Measure.pi fun _ :I=>gaugeHaar)) =_
  simp_rw [originalRawRosterFiberRead944 y hy Q f]

theorem originalRawRosterCommonMarginal944
    {JP:Type*} [Fintype JP] (y:ℝ) (hy:0≤y)
    (QA:I⊕J→SU2) (QP:I⊕JP→SU2)
    (hQ:QA ∘ Sum.inl=QP ∘ Sum.inl)
    (f:(I→SU2)→ℂ)
    (hA:Integrable (fun V:I⊕J→SU2=>f (V ∘ Sum.inl)*(originalRawRosterDensity944 y QA V:ℂ))
      (Measure.pi fun _ :I⊕J=>gaugeHaar))
    (hP:Integrable (fun V:I⊕JP→SU2=>f (V ∘ Sum.inl)*(originalRawRosterDensity944 y QP V:ℂ))
      (Measure.pi fun _ :I⊕JP=>gaugeHaar)) :
    (∫ V:I⊕J→SU2,f (V ∘ Sum.inl)*(originalRawRosterDensity944 y QA V:ℂ)
      ∂(Measure.pi fun _ :I⊕J=>gaugeHaar)) =
    (∫ V:I⊕JP→SU2,f (V ∘ Sum.inl)*(originalRawRosterDensity944 y QP V:ℂ)
      ∂(Measure.pi fun _ :I⊕JP=>gaugeHaar)) := by
  rw [originalRawRosterMarginal944 y hy QA f hA,
    originalRawRosterMarginal944 y hy QP f hP,hQ]

#print axioms originalRawRosterUnit944
#print axioms originalRawRosterSplit944
#print axioms originalRawRosterFiberRead944
#print axioms originalRawRosterMarginal944
#print axioms originalRawRosterCommonMarginal944
end
end XuGap
