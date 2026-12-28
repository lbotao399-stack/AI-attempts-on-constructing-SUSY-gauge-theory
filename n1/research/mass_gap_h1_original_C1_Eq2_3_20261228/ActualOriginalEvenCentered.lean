import XuGap.ActualUniformWardBox
import XuGap.ActualLocalRowFar
import XuGap.ActualPairCenterSplit
import XuGap.ActualTransverseNoConstant
import XuGap.ActualTransverseUniformPair
import XuGap.ActualPairUniformRegular
noncomputable section
open MeasureTheory Real Filter Topology Set Metric
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (B:Module.End ℂ S.resolution.smooth)
 (hReg:ActualSeminormRegular S B) (hSym:B.IsSymmetric)
 {r:ℝ} (hLocal:B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) false)
 (hVar:∀ z:ℂ,oddDiff (X.fields.susy.spin z) B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) true)
 (hDer:∀ z:ℂ,oddDiff (X.fields.susy.spin z*X.fields.susy.spin z) B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) false)
 {E:ℝ} (he:0<E)
include hLocal in
theorem actualOriginalEven_far (W:CoreField S.resolution.smooth) (hW:W∈X.fields.fields univ) (x:Momentum):
    ∀ᶠ n:ℕ in atTop,Commute (S.shiftCore (spaceRay n+x) (actualCenteredCore X B)) W.act:=by
  obtain ⟨i,f,hf,_,rfl⟩:=hW
  let O:=closedBall (0:Momentum) r
  have hW':(X.fields.smear i f).act∈actualLocalLinearRow X.fields (tsupport f) (X.fields.parity i):=
    Submodule.subset_span ⟨i,f,hf,Subset.rfl,rfl,rfl⟩
  filter_upwards [actualLocalRow_farApart (isCompact_closedBall (0:Momentum) r) hf x] with n hn
  have h:=actualLocalLinearRow_pair X.fields hn false (X.fields.parity i)
    (actualLocalRow_shift X O false B hLocal _) hW'
  have hC:Commute (S.shiftCore (spaceRay n+x) B) (X.fields.smear i f).act:=by
    unfold Commute SemiconjBy
    simpa [actualParitySign] using h
  unfold actualCenteredCore JointSpectrum.shiftCore
  simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one]
  rw [←actualPairMoveCore_add,add_neg_cancel,actualPairMoveCore_zero]
  exact hC.sub_left ((Commute.one_left _).smul_left _)

include hLocal in
theorem actualOriginalEven_wardLocal (Q:Module.End ℂ S.resolution.smooth) (p:Bool)
    (hQ:∀ x v,Q (S.translate x v)=S.translate x (Q v))
    (hV:oddDiff Q B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) p)
    (x:Momentum) (y w:Spatial) (hsep:6*r<‖w-y‖):
    Commute (oddDiff Q (S.shiftCore (x+spaceVector y) (actualCenteredCore X B)))
      (S.shiftCore (x+spaceVector w) (actualCenteredCore X B)):=by
  let O:=closedBall (0:Momentum) r
  let a:=x+spaceVector y
  let b:=x+spaceVector w
  have he (z:Momentum):translated z O=closedBall z r:=by
    ext t
    simp [translated,O,Metric.mem_closedBall,dist_eq_norm]
  have hV':S.shiftCore a (oddDiff Q B)∈actualLocalLinearRow X.fields (closedBall a r) p:=by
    rw [←he];exact actualLocalRow_shift X O p _ hV _
  have hB':S.shiftCore b B∈actualLocalLinearRow X.fields (closedBall b r) false:=by
    rw [←he];exact actualLocalRow_shift X O false _ hLocal _
  have hap:apart (closedBall a r) (closedBall b r):=by
    apply equal_time_balls (by rfl)
    change 3*(r+r)<‖(x+spaceVector y)-(x+spaceVector w)‖
    rw [add_sub_add_left_eq_sub,←map_sub,spaceVector_norm,norm_sub_rev]
    linarith
  have hC:Commute (S.shiftCore a (oddDiff Q B)) (S.shiftCore b B):=by
    unfold Commute SemiconjBy
    have h:=actualLocalLinearRow_pair X.fields hap p false hV' hB'
    simpa [actualParitySign] using h
  have hShift (z:Momentum):oddDiff Q (S.shiftCore z B)=S.shiftCore z (oddDiff Q B):=by
    apply LinearMap.ext
    intro v
    exact S.shift_diff z hQ v
  rw [←actualCenteredCore_shift X B,←actualCenteredCore_shift X B]
  unfold actualCenteredCore
  have hconst (F:Module.End ℂ S.resolution.smooth) (a:ℂ):oddDiff Q (F-a • 1)=oddDiff Q F:=by
    unfold oddDiff
    simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
    abel
  rw [hconst,hShift]
  exact hC.sub_right ((Commute.one_right _).smul_right _)

include hReg hSym hLocal hVar hDer in
theorem actualOriginalEven_centeredCrop :
    ∃ C:ℝ,0≤C∧∀ a b c d {δ:ℝ},0<δ→b-a≤δ→d-c≤δ→
      ∃ Y:H→L[ℂ] H,(∀ v:H,Y v=S.cut E (actualCenteredCore X B (X.energy.core he.le v):H))∧
        ‖S.read (actualTransverseCropSymbol E he.le a b c d)*Y*S.read (actualTransverseCropSymbol E he.le a b c d)‖≤C*√δ:=by
  let D (u:Unit):Module.End ℂ S.resolution.smooth:=actualCenteredCore X B
  have hD:ActualUniformSeminormRegular S D:=actualUniformSeminorm_center X
    (ActualUniformSeminormRegular.constant S B hReg)
  have hSym' (u:Unit):(D u).IsSymmetric:=actualCenteredCore_symm X B hSym
  have hLoc' (u:Unit) (z:ℂ) (x:Momentum) (y w:Spatial) (hsep:6*r<‖w-y‖):
      Commute (oddDiff (X.fields.susy.spin z) (S.shiftCore (x+spaceVector y) (D u))) (S.shiftCore (x+spaceVector w) (D u))∧
      Commute (oddDiff ((X.fields.susy.spin z)*(X.fields.susy.spin z)) (S.shiftCore (x+spaceVector y) (D u))) (S.shiftCore (x+spaceVector w) (D u)):=by
    let Q:=X.fields.susy.spin z
    have hQ:∀ x v,Q (S.translate x v)=S.translate x (Q v):=fun x v=>X.shift_spin x z v
    have hQ2:∀ x v,(Q*Q) (S.translate x v)=S.translate x ((Q*Q) v):=by intro x v; simp only [Module.End.mul_apply,hQ]
    exact ⟨actualOriginalEven_wardLocal X B hLocal Q true hQ (hVar z) x y w hsep,
      actualOriginalEven_wardLocal X B hLocal (Q*Q) false hQ2 (hDer z) x y w hsep⟩
  obtain ⟨K,hK,hFull⟩:=actualUniformWard_box X he D hD (6*r) hSym' hLoc'
  obtain ⟨Y,hY,hNo⟩:=actualCoreCompression_noConstant X (D ()) (actualOriginalEven_far X B hLocal)
    (ActualUniformSeminormRegular.each S hD ()) (actualCenteredCore_vacuum X B) he
  obtain ⟨C,hC,h⟩:=actualTransverse_centered_fromNoConstant X he K hK
  refine ⟨C,hC,fun a b c d δ hd hab hcd=>⟨Y,hY,?_⟩⟩
  simpa only [actualCrop_moving_zero he] using (h a b c d hd hab hcd Y hNo (hFull () Y hY))
#print axioms XuGap.actualOriginalEven_far
#print axioms XuGap.actualOriginalEven_wardLocal
#print axioms XuGap.actualOriginalEven_centeredCrop
end XuGap
