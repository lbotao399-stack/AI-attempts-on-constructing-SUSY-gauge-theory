import XuGap.ActualFaithfulLabelForms
noncomputable section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace XuGap
variable {H ι L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H} (Z:ContinuumSector S L ι)
  (K:ActualOperators8Labels Z.fields) (A:ActualFreeFZAnchors Z.fields)
  (L₀:ActualFreeLabelClosure Z.fields)
/-- A literal common label read on real compact tests determines the
actual faithful chart point form, for every pair of smooth vectors. -/
theorem actualFaithfulChart_form_of_RealRead
    (v:ActualFaithfulFieldSpace Z.fields K A) (p:Bool) (i:ι)
    (hReal:∀ t:OriginalRealCompactTest,
      (actualFaithfulPointMultiplet Z.fields K A).smear t p v=(Z.fields.smear i t.val).act)
    (x:Momentum) (u w:S.resolution.smooth):
    (Z.fields.form ((actualFaithfulChart Z K A L₀).label p v)).read x u w=
      (Z.fields.form i).read x u w:=by
  let C:=actualFaithfulChart Z K A L₀
  let j:=C.label p v
  change (Z.fields.form j).read x u w=_
  apply sub_eq_zero.mp
  apply actualCompactTest_detect
    (G:=fun y=>(Z.fields.form j).read y u w-(Z.fields.form i).read y u w)
    (((Z.fields.form j).continuous u w).sub ((Z.fields.form i).continuous u w))
  intro f hf
  have hS:(Z.fields.smear j f).act=(Z.fields.smear i f).act:=by
    rw [←C.sample f hf p v,hReal,hReal]
    change (Z.fields.smear i (actualChartTest f).1.val).act+
      Complex.I • (Z.fields.smear i (actualChartTest f).2.val).act=_
    rw [(actualChartTest_eq f hf).1,(actualChartTest_eq f hf).2]
    exact actualPhysicalCompactSmear_split Z i f hf
  simp_rw [mul_sub]
  rw [integral_sub (actualOriginalForm_test_integrable Z j f u w)
    (actualOriginalForm_test_integrable Z i f u w),←Z.fields.sample j f hf u w,
    ←Z.fields.sample i f hf u w,hS,sub_self]

/-- All fields in the actual faithful quotient, read by a single actual
common-label map, retain their SAME original point forms. -/
theorem actualFaithfulChart_commonForms {W:Type}
    (e:ActualFaithfulFieldSpace Z.fields K A→W) (label:Bool→W→ι)
    (h:∀ t p v,(actualFaithfulPointMultiplet Z.fields K A).smear t p v=
      (Z.fields.smear (label p (e v)) t.val).act)
    (v:ActualFaithfulFieldSpace Z.fields K A) (x:Momentum) (u w:S.resolution.smooth):
    (Z.fields.form ((actualFaithfulChart Z K A L₀).label false v)).read x u w+
    (Z.fields.form ((actualFaithfulChart Z K A L₀).label true v)).read x u w=
      (Z.fields.form (label false (e v))).read x u w+
      (Z.fields.form (label true (e v))).read x u w:=by
  rw [actualFaithfulChart_form_of_RealRead Z K A L₀ v false (label false (e v)) (fun t=>h t false v),
    actualFaithfulChart_form_of_RealRead Z K A L₀ v true (label true (e v)) (fun t=>h t true v)]
#print axioms XuGap.actualFaithfulChart_form_of_RealRead
#print axioms XuGap.actualFaithfulChart_commonForms
end XuGap
