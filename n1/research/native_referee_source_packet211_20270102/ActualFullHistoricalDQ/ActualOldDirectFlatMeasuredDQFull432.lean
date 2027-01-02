import ActualOldFlatProtectedMeanTangent432

/-! Literal original flat DQ column sum; complete numbered
physical fine link×color roster, no fitted derivative matrix. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {n:ℕ}[NeZero n]
theorem actualOldNativeSignedSumAdd432(A B:Cochain n)(x:Site n)(p:List Step):
    sumSigned (A+B) x p=sumSigned A x p+sumSigned B x p:=by
  induction p generalizing x with
  | nil=>simp [sumSigned]
  | cons s p ih=>cases s <;> simp [sumSigned,stepVal,Pi.add_apply,ih] <;> ring
theorem actualOldNativeSignedSumSmul432(a:ℝ)(A:Cochain n)(x:Site n)(p:List Step):
    sumSigned (a • A) x p=a*sumSigned A x p:=by
  induction p generalizing x with
  | nil=>simp [sumSigned]
  | cons s p ih=>cases s <;> simp [sumSigned,stepVal,Pi.smul_apply,smul_eq_mul,ih] <;> ring

variable (N:ℕ+) {I:Type}[Fintype I][Nonempty I][DecidableEq I] {L J:ℕ}
def actualFirstRecordRootedBondLM432(D:ActualFirstProtectedBondRecord432 N (I:=I) L J):
    Cochain N.val→ₗ[ℝ]ℝ where
  toFun:=actualFirstRecordRootedBondLinear432 D
  map_add' A B:=by
    unfold actualFirstRecordRootedBondLinear432 rootedBond frameResponse
    simp only [actualOldNativeSignedSumAdd432, mul_add,Finset.sum_add_distrib,neg_add,add_div]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  map_smul' a A:=by
    unfold actualFirstRecordRootedBondLinear432 rootedBond frameResponse
    simp only [actualOldNativeSignedSumSmul432,smul_eq_mul,RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    simp_rw [←mul_assoc, mul_comm _ a, mul_assoc, ←Finset.mul_sum]
    ring

theorem actualOldDirectFlatMeasuredDQFull432(hL:0<L)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(hzL:D.zL=0)(hzR:D.zR=0)
    (A:ActualFrameInput N.val)(c:Fin 3):
    (∑q:ActualOldDirectCol432 N,actualOldDirectReferenceDQValue432 N (fun _=>1) D c q*A q)=
      actualFirstRecordRootedBondLinear432 D (fun e=>A (e,c)):=by
  classical
  simp_rw [actualOldDirectFlatMeasuredDQ432 N hL D hzL hzR]
  let f:=actualFirstRecordRootedBondLM432 N D
  change (∑q:ActualOldDirectCol432 N, f (fun e=>actualOldDirectFrameInput432 N q (e,c))*A q)=f _
  have hs:(∑q:ActualOldDirectCol432 N,A q • (fun e:Link N.val=>actualOldDirectFrameInput432 N q (e,c)))=(fun e=>A (e,c)):=by
    funext e
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,actualOldDirectFrameInput432]
    rw [Finset.sum_eq_single (e,c)]
    · simp
    · intro q _ hq
      rw [if_neg (Ne.symm hq),mul_zero]
    · simp
  simp_rw [mul_comm (_ : ℝ) (A _),←smul_eq_mul,←map_smul]
  rw [←map_sum,hs]
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldDirectFlatMeasuredDQFull432
