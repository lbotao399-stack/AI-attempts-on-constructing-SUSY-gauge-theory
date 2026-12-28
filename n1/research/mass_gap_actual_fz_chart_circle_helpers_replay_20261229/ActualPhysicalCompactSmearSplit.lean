import XuGap.ActualChartRealTests
import XuGap.ActualUnitTimeLinear
noncomputable section
open MeasureTheory Filter
open scoped SchwartzMap InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H} (Z:ContinuumSector S L ι)
theorem actualPhysicalCompactSmear_zero (i:ι):(Z.fields.smear i 0).act=0:=by
  apply LinearMap.ext
  intro v
  apply actualSmoothCore_inner_ext S
  intro u
  change ⟪(u:H),((Z.fields.smear i 0).act v:H)⟫_ℂ =
    ⟪(u:H),(((0:Module.End ℂ S.resolution.smooth) v):H)⟫_ℂ
  have hz : HasCompactSupport (⇑(0:SpaceTest):Momentum→ℂ) := actualRealCompactTestZero.property.1
  rw [LinearMap.zero_apply,Submodule.coe_zero,inner_zero_right,Z.fields.sample i 0 hz]
  simp
theorem actualPhysicalCompactSmear_split (i:ι) (f:SpaceTest) (hf:HasCompactSupport (⇑f:Momentum→ℂ)):
    (Z.fields.smear i (actualChartReal f)).act+
      Complex.I • (Z.fields.smear i (actualChartImag f)).act=(Z.fields.smear i f).act:=by
  apply LinearMap.ext
  intro v
  apply actualSmoothCore_inner_ext S
  intro u
  change ⟪(u:H),(((Z.fields.smear i (actualChartReal f)).act+
    Complex.I • (Z.fields.smear i (actualChartImag f)).act) v:H)⟫_ℂ=_
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Submodule.coe_add,Submodule.coe_smul,inner_add_right,inner_smul_right]
  rw [Z.fields.sample i (actualChartReal f) (actualChartReal_compact f hf),
    Z.fields.sample i (actualChartImag f) (actualChartImag_compact f hf),
    Z.fields.sample i f hf,←integral_const_mul]
  have hf1 : Integrable (actualChartReal f : Momentum→ℂ) := (actualChartReal f).integrable
  have hf2 : Integrable (actualChartImag f : Momentum→ℂ) := (actualChartImag f).integrable
  have h1 : Integrable (fun x=>actualChartReal f x*(Z.fields.form i).read x u v) := by
    simpa only [mul_comm] using hf1.bdd_mul' ((Z.fields.form i).continuous u v).aestronglyMeasurable
      (Eventually.of_forall fun x=>(Z.fields.form i).bound x u v)
  have h2 : Integrable (fun x=>actualChartImag f x*(Z.fields.form i).read x u v) := by
    simpa only [mul_comm] using hf2.bdd_mul' ((Z.fields.form i).continuous u v).aestronglyMeasurable
      (Eventually.of_forall fun x=>(Z.fields.form i).bound x u v)
  calc
    _ = (∫ x:Momentum, actualChartReal f x*(Z.fields.form i).read x u v+
        Complex.I*(actualChartImag f x*(Z.fields.form i).read x u v)) :=
      (integral_add h1 (h2.const_mul Complex.I)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      have hh:=congrArg (fun g:SpaceTest=>g x) (actualChartRealImag_eq f)
      simp only [SchwartzMap.add_apply,SchwartzMap.smul_apply,smul_eq_mul] at hh
      rw [←hh]
      ring
#print axioms XuGap.actualPhysicalCompactSmear_zero
#print axioms XuGap.actualPhysicalCompactSmear_split
end XuGap
