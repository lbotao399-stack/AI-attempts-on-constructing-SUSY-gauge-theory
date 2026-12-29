import XuGap.ActualFaithfulLabelForms
noncomputable section
open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace SchwartzMap
namespace XuGap
variable {H W L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L] {S:JointSpectrum H}
  (Z:ContinuumSector S L (Bool×W))
  (R:OriginalRealCompactTest→Bool→W→ₗ[ℂ]Module.End ℂ S.resolution.smooth)
  (read:∀ f p w,R f p w=(Z.fields.smear (p,w) f.val).act)
def actualTaggedCompactSmear (f:SpaceTest) (p:Bool):W→ₗ[ℂ]Module.End ℂ S.resolution.smooth:=
  R (actualChartTest f).1 p+Complex.I • R (actualChartTest f).2 p
include read in
theorem actualTaggedCompactSmear_read (f:SpaceTest) (hf:HasCompactSupport (⇑f:Momentum→ℂ))
    (p:Bool) (w:W):actualTaggedCompactSmear R f p w=(Z.fields.smear (p,w) f).act:=by
  change R (actualChartTest f).1 p w+Complex.I • R (actualChartTest f).2 p w=_
  rw [read,read,(actualChartTest_eq f hf).1,(actualChartTest_eq f hf).2]
  exact actualPhysicalCompactSmear_split Z (p,w) f hf
include R read in
/-- Original common complex linearity of the ACTUAL continuous point
read follows from true compact source linearity, not a new form. -/
def actualTaggedPointRead (p:Bool) (x:Momentum) (u v:S.resolution.smooth):W→ₗ[ℂ]ℂ where
  toFun w:=(Z.fields.form (p,w)).read x u v
  map_add' w z:=by
    change (Z.fields.form (p,w+z)).read x u v=
      (Z.fields.form (p,w)).read x u v+(Z.fields.form (p,z)).read x u v
    apply sub_eq_zero.mp
    apply actualCompactTest_detect (G:=fun y=>(Z.fields.form (p,w+z)).read y u v-
      ((Z.fields.form (p,w)).read y u v+(Z.fields.form (p,z)).read y u v))
      (((Z.fields.form (p,w+z)).continuous u v).sub
        (((Z.fields.form (p,w)).continuous u v).add ((Z.fields.form (p,z)).continuous u v)))
    intro f hf
    have hOp:=map_add (actualTaggedCompactSmear R f p) w z
    simp only [actualTaggedCompactSmear_read Z R read f hf] at hOp
    simp_rw [mul_sub,mul_add]
    have h1:=actualOriginalForm_test_integrable Z (p,w+z) f u v
    have h2:=actualOriginalForm_test_integrable Z (p,w) f u v
    have h3:=actualOriginalForm_test_integrable Z (p,z) f u v
    calc
      _ = (∫ y,f y*(Z.fields.form (p,w+z)).read y u v) -
          (∫ y,f y*(Z.fields.form (p,w)).read y u v+f y*(Z.fields.form (p,z)).read y u v) :=
        integral_sub h1 (h2.add h3)
      _ = _ := by
        rw [integral_add h2 h3,←Z.fields.sample (p,w+z) f hf u v,
          ←Z.fields.sample (p,w) f hf u v,←Z.fields.sample (p,z) f hf u v,
          hOp,LinearMap.add_apply,Submodule.coe_add,inner_add_right,sub_self]
  map_smul' c w:=by
    change (Z.fields.form (p,c • w)).read x u v=c*(Z.fields.form (p,w)).read x u v
    apply sub_eq_zero.mp
    apply actualCompactTest_detect (G:=fun y=>(Z.fields.form (p,c • w)).read y u v-
      c*(Z.fields.form (p,w)).read y u v)
      (((Z.fields.form (p,c • w)).continuous u v).sub
        (continuous_const.mul ((Z.fields.form (p,w)).continuous u v)))
    intro f hf
    have hOp:=map_smul (actualTaggedCompactSmear R f p) c w
    simp only [actualTaggedCompactSmear_read Z R read f hf] at hOp
    have hG:(fun y=>f y*((Z.fields.form (p,c • w)).read y u v-c*(Z.fields.form (p,w)).read y u v))=
        (fun y=>f y*(Z.fields.form (p,c • w)).read y u v-c*(f y*(Z.fields.form (p,w)).read y u v)):=by
      funext y;ring
    rw [hG]
    have h1:=actualOriginalForm_test_integrable Z (p,c • w) f u v
    have h2:=actualOriginalForm_test_integrable Z (p,w) f u v
    calc
      _ = (∫ y,f y*(Z.fields.form (p,c • w)).read y u v) -
          (∫ y,c*(f y*(Z.fields.form (p,w)).read y u v)) :=
        integral_sub h1 (h2.const_mul c)
      _ = _ := by
        rw [integral_const_mul,←Z.fields.sample (p,c • w) f hf u v,
          ←Z.fields.sample (p,w) f hf u v,hOp,LinearMap.smul_apply,Submodule.coe_smul,
          inner_smul_right,sub_self]
#print axioms XuGap.actualTaggedCompactSmear_read
#print axioms XuGap.actualTaggedPointRead
end XuGap
