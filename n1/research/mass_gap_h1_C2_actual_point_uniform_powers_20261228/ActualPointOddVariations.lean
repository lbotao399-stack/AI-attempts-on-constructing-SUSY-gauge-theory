import XuGap.ActualCompactTestDetection
import XuGap.ActualOperators8Catalogue
import XuGap.RealCutoff
noncomputable section
open MeasureTheory
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (i j:ι) (hi:X.fields.parity i=false)
 (Q Qadj:Module.End ℂ S.resolution.smooth)
 (hAdj:∀ u v:S.resolution.smooth,⟪(Q u:H),(v:H)⟫_ℂ=⟪(u:H),(Qadj v:H)⟫_ℂ)
 (hVar:∀ f:SpaceTest,HasCompactSupport (⇑f:Momentum→ℂ)→
      gradedDiff Q (X.fields.smear i f).act (X.fields.parity i)=(X.fields.smear j f).act)
include hi hAdj hVar in
theorem actualPoint_evenVariation_matrix (x:Momentum) (u v:S.resolution.smooth):
    (X.fields.form j).read x u v=
      (X.fields.form i).read x (Qadj u) v-(X.fields.form i).read x u (Q v):=by
  let G (z:Momentum):=(X.fields.form j).read z u v-
    ((X.fields.form i).read z (Qadj u) v-(X.fields.form i).read z u (Q v))
  have hG:Continuous G:=((X.fields.form j).continuous u v).sub
    (((X.fields.form i).continuous (Qadj u) v).sub ((X.fields.form i).continuous u (Q v)))
  have hzero:=actualCompactTest_detect G hG (fun f hf=>?_) x
  · exact sub_eq_zero.mp hzero
  have ha:=congrArg (fun A:Module.End ℂ S.resolution.smooth=>⟪(u:H),(A v:H)⟫_ℂ) (hVar f hf)
  simp only [hi,gradedDiff,Bool.false_eq_true,if_false,oddDiff,LinearMap.sub_apply,Module.End.mul_apply,Submodule.coe_sub,inner_sub_right] at ha
  have hh:⟪(u:H),(Q ((X.fields.smear i f).act v):H)⟫_ℂ=
      ⟪(Qadj u:H),((X.fields.smear i f).act v:H)⟫_ℂ:=by
    calc
      _ = star ⟪(Q ((X.fields.smear i f).act v):H),(u:H)⟫_ℂ:=(inner_conj_symm (u:H) (Q ((X.fields.smear i f).act v):H)).symm
      _ = star ⟪((X.fields.smear i f).act v:H),(Qadj u:H)⟫_ℂ:=congrArg star (hAdj _ _)
      _ = _:=inner_conj_symm _ _
  rw [hh,X.fields.sample i f hf,X.fields.sample i f hf,X.fields.sample j f hf] at ha
  have hI (a:ι) (U V:S.resolution.smooth):Integrable (fun y=>f y*(X.fields.form a).read y U V):=
    (f.continuous.mul ((X.fields.form a).continuous U V)).integrable_of_hasCompactSupport hf.mul_right
  unfold G
  simp_rw [mul_sub]
  let A (y:Momentum):=f y*(X.fields.form j).read y u v
  let B (y:Momentum):=f y*(X.fields.form i).read y (Qadj u) v
  let C (y:Momentum):=f y*(X.fields.form i).read y u (Q v)
  change (∫ y,A y-(B-C) y)=0
  rw [integral_sub (hI j u v) ((hI i (Qadj u) v).sub (hI i u (Q v)))]
  change (∫ y,A y)-(∫ y,B y-C y)=0
  rw [integral_sub (hI i (Qadj u) v) (hI i u (Q v))]
  change _-((∫ y,f y*(X.fields.form i).read y (Qadj u) v)-(∫ y,f y*(X.fields.form i).read y u (Q v)))=0
  rw [ha,sub_self]
#print axioms XuGap.actualPoint_evenVariation_matrix
end XuGap
