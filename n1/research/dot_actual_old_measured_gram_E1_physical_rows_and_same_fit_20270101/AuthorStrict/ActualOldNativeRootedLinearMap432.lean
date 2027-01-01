import ActualProtectedRecordRootedLinearCore432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
def actualOldNativeSignedStepMap432(x:Site N.val)(s:Step):Cochain N.val→ₗ[ℝ]ℝ where
  toFun A:=stepVal A x s
  map_add' A B:=by cases s <;> simp [stepVal,Pi.add_apply] <;> ring
  map_smul' r A:=by cases s <;> simp [stepVal,Pi.smul_apply,smul_eq_mul,mul_neg]
def actualOldNativeSignedPathMap432(x:Site N.val):List Step→Cochain N.val→ₗ[ℝ]ℝ
  | []=>0
  | s::p=>actualOldNativeSignedStepMap432 x s+actualOldNativeSignedPathMap432 (stepEnd x s) p
theorem actualOldNativeSignedPathMapRead432(x:Site N.val)(p:List Step)(A:Cochain N.val):
    actualOldNativeSignedPathMap432 x p A=sumSigned A x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [actualOldNativeSignedPathMap432,LinearMap.add_apply,sumSigned,ih]
    rfl
def actualOldNativeFrameResponseMap432{S O:Type}[Fintype S][Fintype O]
    (site:S→Site N.val)(path:S→S→O→List Step)(w:O→ℝ)(x:S):Cochain N.val→ₗ[ℝ]ℝ:=
  (-1/(Fintype.card S:ℝ)) • ∑y:S,∑o:O,w o • actualOldNativeSignedPathMap432 (site x) (path x y o)
theorem actualOldNativeFrameResponseMapRead432{S O:Type}[Fintype S][Fintype O]
    (site:S→Site N.val)(path:S→S→O→List Step)(w:O→ℝ)(x:S)(A:Cochain N.val):
    actualOldNativeFrameResponseMap432 site path w x A=frameResponse site path w A x:=by
  unfold actualOldNativeFrameResponseMap432 frameResponse
  simp only [LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul,actualOldNativeSignedPathMapRead432]
  ring
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
def actualOldNativeRecordLinearMap432(D:ActualFirstProtectedBondRecord432 N (I:=I) L J):
    Cochain N.val→ₗ[ℝ]ℝ:=
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  ∑d:ActualFirstVariableOffsetChoice L J,((1:ℝ)/(L:ℝ)^(4*J)) •
    (actualOldNativeFrameResponseMap432 WL.site WL.pair WL.weight (D.member d)-
      actualOldNativeFrameResponseMap432 WL.site WL.pair WL.weight D.r0+
      actualOldNativeSignedPathMap432 (WL.site (D.member d)) (List.replicate L (.inl D.axis))-
      (actualOldNativeFrameResponseMap432 WR.site WR.pair WR.weight (D.member d)-
        actualOldNativeFrameResponseMap432 WR.site WR.pair WR.weight D.r0))
theorem actualOldNativeRecordLinearMapRead432(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (A:Cochain N.val):
    actualOldNativeRecordLinearMap432 D A=actualFirstRecordRootedBondLinear432 D A:=by
  unfold actualOldNativeRecordLinearMap432 actualFirstRecordRootedBondLinear432 rootedBond
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.add_apply,
    smul_eq_mul,actualOldNativeFrameResponseMapRead432,actualOldNativeSignedPathMapRead432]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRecordLinearMapRead432
