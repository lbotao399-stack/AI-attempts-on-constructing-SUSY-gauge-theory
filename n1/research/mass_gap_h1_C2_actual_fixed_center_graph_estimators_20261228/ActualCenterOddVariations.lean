import XuGap.ActualCompactTestDetection
import XuGap.ActualCenterPointTransport
import XuGap.ActualOperators8Catalogue
import XuGap.RealCutoff
noncomputable section
open MeasureTheory
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H}
 (F G:PointForm S.resolution.pieces)
 (A B:SpaceTest→Module.End ℂ S.resolution.smooth)
 (hASample:∀ f:SpaceTest,HasCompactSupport (⇑f:Momentum→ℂ)→∀ u v:S.resolution.smooth,
    ⟪(u:H),(A f v:H)⟫_ℂ=∫ y,f y*F.read y u v)
 (hBSample:∀ f:SpaceTest,HasCompactSupport (⇑f:Momentum→ℂ)→∀ u v:S.resolution.smooth,
    ⟪(u:H),(B f v:H)⟫_ℂ=∫ y,f y*G.read y u v)
 (Q Qadj:Module.End ℂ S.resolution.smooth)
 (hAdj:∀ u v:S.resolution.smooth,⟪(Q u:H),(v:H)⟫_ℂ=⟪(u:H),(Qadj v:H)⟫_ℂ)
 (hVar:∀ f:SpaceTest,HasCompactSupport (⇑f:Momentum→ℂ)→
      gradedDiff Q (A f) false=B f)
omit [CompleteSpace H] in
include hAdj hVar hASample hBSample in
theorem actualCenter_evenVariation_matrix (x:Momentum) (u v:S.resolution.smooth):
    G.read x u v=
      F.read x (Qadj u) v-F.read x u (Q v):=by
  let J (z:Momentum):=G.read z u v-
    (F.read z (Qadj u) v-F.read z u (Q v))
  have hG:Continuous J:=(G.continuous u v).sub
    ((F.continuous (Qadj u) v).sub (F.continuous u (Q v)))
  have hzero:=actualCompactTest_detect J hG (fun f hf=>?_) x
  · exact sub_eq_zero.mp hzero
  have ha:=congrArg (fun A:Module.End ℂ S.resolution.smooth=>⟪(u:H),(A v:H)⟫_ℂ) (hVar f hf)
  simp only [gradedDiff,Bool.false_eq_true,if_false,oddDiff,LinearMap.sub_apply,Module.End.mul_apply,Submodule.coe_sub,inner_sub_right] at ha
  have hh:⟪(u:H),(Q (A f v):H)⟫_ℂ=
      ⟪(Qadj u:H),(A f v:H)⟫_ℂ:=by
    calc
      _ = star ⟪(Q (A f v):H),(u:H)⟫_ℂ:=(inner_conj_symm (u:H) (Q (A f v):H)).symm
      _ = star ⟪(A f v:H),(Qadj u:H)⟫_ℂ:=congrArg star (hAdj _ _)
      _ = _:=inner_conj_symm _ _
  rw [hh,hASample f hf,hASample f hf,hBSample f hf] at ha
  have hI (a:PointForm S.resolution.pieces) (U V:S.resolution.smooth):Integrable (fun y=>f y*a.read y U V):=
    (f.continuous.mul (a.continuous U V)).integrable_of_hasCompactSupport hf.mul_right
  unfold J
  simp_rw [mul_sub]
  let A₀ (y:Momentum):=f y*G.read y u v
  let B₀ (y:Momentum):=f y*F.read y (Qadj u) v
  let C (y:Momentum):=f y*F.read y u (Q v)
  change (∫ y,A₀ y-(B₀-C) y)=0
  rw [integral_sub (hI G u v) ((hI F (Qadj u) v).sub (hI F u (Q v)))]
  change (∫ y,A₀ y)-(∫ y,B₀ y-C y)=0
  rw [integral_sub (hI F (Qadj u) v) (hI F u (Q v))]
  change _-((∫ y,f y*F.read y (Qadj u) v)-(∫ y,f y*F.read y u (Q v)))=0
  rw [ha,sub_self]
#print axioms XuGap.actualCenter_evenVariation_matrix
end XuGap
