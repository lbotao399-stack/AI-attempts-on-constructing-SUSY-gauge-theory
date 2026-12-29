import XuGap.ActualFaithfulLabelPoint
import XuGap.ActualCompactTestDetection
noncomputable section
open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H} (Z:ContinuumSector S L ι)
  (K:ActualOperators8Labels Z.fields) (A:ActualFreeFZAnchors Z.fields)
  (L₀:ActualFreeLabelClosure Z.fields)
theorem actualOriginalForm_test_integrable (i:ι) (f:SpaceTest) (u v:S.resolution.smooth):
    Integrable (fun x=>f x*(Z.fields.form i).read x u v):=by
  simpa only [mul_comm] using f.integrable.bdd_mul' ((Z.fields.form i).continuous u v).aestronglyMeasurable
    (Eventually.of_forall fun x=>(Z.fields.form i).bound x u v)
/-- The chart's chosen labels give the original literal point forms on ALL
smooth vectors, by actual compact testing and continuity, not only at cuts. -/
theorem actualFaithfulLabel_form (i:ι) (p:Bool) (x:Momentum) (u v:S.resolution.smooth):
    (Z.fields.form ((actualFaithfulChart Z K A L₀).label p (actualFaithfulLabel Z K A i))).read x u v=
      if Z.fields.parity i=p then (Z.fields.form i).read x u v else 0:=by
  let C:=actualFaithfulChart Z K A L₀
  let V:=actualFaithfulLabel Z K A i
  let j:=C.label p V
  change (Z.fields.form j).read x u v=_
  by_cases hp:Z.fields.parity i=p
  · rw [if_pos hp]
    apply sub_eq_zero.mp
    apply actualCompactTest_detect
      (G:=fun y=>(Z.fields.form j).read y u v-(Z.fields.form i).read y u v)
      (((Z.fields.form j).continuous u v).sub ((Z.fields.form i).continuous u v))
    intro f hf
    have hS:(Z.fields.smear j f).act=(Z.fields.smear i f).act:=by
      have h:=C.sample f hf p V
      change C.readTest p f V=(Z.fields.smear j f).act at h
      rw [←h,←hp]
      exact actualFaithfulLabel_compact Z K A L₀ i f hf
    simp_rw [mul_sub]
    rw [integral_sub (actualOriginalForm_test_integrable Z j f u v)
      (actualOriginalForm_test_integrable Z i f u v),←Z.fields.sample j f hf u v,
      ←Z.fields.sample i f hf u v,hS,sub_self]
  · rw [if_neg hp]
    apply actualCompactTest_detect _ ((Z.fields.form j).continuous u v)
    intro f hf
    have hS:(Z.fields.smear j f).act=0:=by
      rw [←C.sample f hf p V]
      change (actualFaithfulPointMultiplet Z.fields K A).smear (actualChartTest f).1 p V+
        Complex.I • (actualFaithfulPointMultiplet Z.fields K A).smear (actualChartTest f).2 p V=0
      rw [show V=actualFaithfulLabel Z K A i from rfl,actualFaithfulLabel_real,actualFaithfulLabel_real]
      simp only [if_neg hp,smul_zero,add_zero]
    rw [←Z.fields.sample j f hf u v,hS,LinearMap.zero_apply,Submodule.coe_zero,inner_zero_right]
theorem actualFaithfulLabel_full_read (i:ι) (x:Momentum) (u v:S.resolution.smooth):
    (Z.fields.form ((actualFaithfulChart Z K A L₀).label false (actualFaithfulLabel Z K A i))).read x u v+
    (Z.fields.form ((actualFaithfulChart Z K A L₀).label true (actualFaithfulLabel Z K A i))).read x u v=
      (Z.fields.form i).read x u v:=by
  rw [actualFaithfulLabel_form,actualFaithfulLabel_form]
  cases Z.fields.parity i <;> simp
#print axioms XuGap.actualOriginalForm_test_integrable
#print axioms XuGap.actualFaithfulLabel_form
#print axioms XuGap.actualFaithfulLabel_full_read
end XuGap
