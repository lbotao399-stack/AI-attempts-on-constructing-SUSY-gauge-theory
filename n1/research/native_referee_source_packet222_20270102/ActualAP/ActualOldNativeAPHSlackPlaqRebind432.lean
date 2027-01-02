import ActualOldNativeAPShiftSpinRebind432
import XuGap.ActualU1GaugeAdmissionU01
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
def actualOldNativeAPReindex432:
    YM.CF.Op (YM.CF.Lat.Tx N (Fin 3))≃ₐ[ℝ] Op N.val:=
  Matrix.reindexAlgEquiv ℝ ℂ (actualOldNativeAPSlotEquiv432 N).symm
theorem actualOldNativeAPReindexStar432(A:YM.CF.Op (YM.CF.Lat.Tx N (Fin 3))):
    actualOldNativeAPReindex432 N (star A)=star (actualOldNativeAPReindex432 N A):=by
  ext i j;rfl
theorem actualOldNativeAPWilsonHRebind432(U:Config N.val)(cut:NativeSite N.val):
    actualOldNativeAPReindex432 N
       (YM.CF.Lat.frame actualOldNativeAPAdjointHom432 (actualOldNativeAPLiftConfig432 N U) cut).H=
      actualOldNativeBareCutH432 cut U:=by
  let W:=YM.CF.Lat.frame actualOldNativeAPAdjointHom432 (actualOldNativeAPLiftConfig432 N U) cut
  let Q:=actualOldNativeAPReindex432 N
  have hT(i:Fin 4):Q (W.T i)=actualOldNativeBareCutShift432 cut U i:=
    actualOldNativeAPShiftRebind432 N U cut i
  have hG(i:Fin 4):Q (W.gamma i)=liftSpin (gammaSpin i):=
    actualOldNativeAPSpinRebind432 N (YM.CF.gammaOp i)
  have hC:Q W.chir=chir:=actualOldNativeAPSpinRebind432 N YM.CF.grading
  have hTs(i:Fin 4):Q (star (W.T i))=star (actualOldNativeBareCutShift432 cut U i):=by
    rw [show Q (star (W.T i))=star (Q (W.T i)) from actualOldNativeAPReindexStar432 N _,hT]
  change Q (W.chir * (-1+∑i:Fin 4,((1-(1/2:ℝ) • (W.T i+star (W.T i)))+
      W.gamma i*((1/2:ℝ) • (W.T i-star (W.T i))))))=_
  unfold actualOldNativeBareCutH432
  simp only [map_mul,map_add,map_neg,map_one,map_sum,map_sub,map_smul,hT,hTs,hG,hC]
  have hh:RCLike.ofReal (K:=ℂ) (1/2:ℝ)=(1/2:ℂ):=by
    change ((1/2:ℝ):ℂ)=_;norm_num
  simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),hh]
theorem actualOldNativeAPSlackRebind432(U:Config N.val)(cut:NativeSite N.val):
    actualOldNativeAPReindex432 N
       (YM.CF.slack (YM.CF.Lat.frame actualOldNativeAPAdjointHom432 (actualOldNativeAPLiftConfig432 N U) cut).H)=
      actualOldNativeBareCutSlack432 cut U:=by
  let W:=YM.CF.Lat.frame actualOldNativeAPAdjointHom432 (actualOldNativeAPLiftConfig432 N U) cut
  let Q:=actualOldNativeAPReindex432 N
  change Q (1-(1/256:ℝ) • W.H^2)=_
  rw [map_sub,map_one,map_smul,map_pow]
  rw [show Q W.H=actualOldNativeBareCutH432 cut U from actualOldNativeAPWilsonHRebind432 N U cut]
  unfold actualOldNativeBareCutSlack432 slack
  have hh:RCLike.ofReal (K:=ℂ) (1/256:ℝ)=(1/256:ℂ):=by
    change ((1/256:ℝ):ℂ)=_;norm_num
  simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),hh]
theorem actualOldNativeAPPlaquetteGroupRebind432(U:Config N.val)(x:Site N.val)(i j:Fin 4):
    YM.Lattice.travel (actualOldNativeAPLiftConfig432 N U) (toNativeSite x) (YM.Lattice.square i j)=
      plaquetteGroup U x i j:=by
  let V:=actualOldNativeAPLiftConfig432 N U
  let y:=toNativeSite x
  have hlink(z:Site N.val)(i:Fin 4):V (toNativeSite z,i)=U (z,i):=
    congrArg (fun z=>U (z,i)) ((actualOldNativeAPSiteEquiv432 N).symm_apply_apply z)
  change YM.Lattice.travel V y (YM.Lattice.square i j)=_
  simp only [YM.Lattice.square,YM.Lattice.travel,YM.Lattice.Step.pos_read,YM.Lattice.Step.vec_pos,
    YM.Lattice.Step.neg_read,YM.Lattice.Step.vec_neg,mul_one]
  rw [show y+YM.Lattice.step i+YM.Lattice.step j+-YM.Lattice.step i-YM.Lattice.step j=y by abel,
      show y+YM.Lattice.step i+YM.Lattice.step j-YM.Lattice.step i=y+YM.Lattice.step j by abel]
  change V (toNativeSite x,i)*(V (toNativeSite x+YM.Lattice.step i,j)*
    ((V (toNativeSite x+YM.Lattice.step j,i))⁻¹*(V (toNativeSite x,j))⁻¹))=_
  rw [←actualOldNativeAPSiteAdvance432 N x i,←actualOldNativeAPSiteAdvance432 N x j]
  unfold plaquetteGroup
  simp only [hlink,mul_assoc]
theorem actualOldNativeAPPlaquetteRegular432(U:Config N.val)
    (h:∀x:Site N.val,∀i j:Fin 4,i≠j→‖adMatrix (plaquetteGroup U x i j)-1‖≤1/60):
    YM.CF.Lat.PlaqBound actualOldNativeAPAdjointHom432 (actualOldNativeAPLiftConfig432 N U) (1/60):=by
  intro y i j hij
  let e:=actualOldNativeAPSiteEquiv432 N
  obtain ⟨x,hx⟩:=e.surjective y
  change toNativeSite x=y at hx
  rw [←hx,actualOldNativeAPPlaquetteGroupRebind432 N U x i j]
  exact h x i j hij
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAPWilsonHRebind432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAPSlackRebind432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAPPlaquetteGroupRebind432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAPPlaquetteRegular432
