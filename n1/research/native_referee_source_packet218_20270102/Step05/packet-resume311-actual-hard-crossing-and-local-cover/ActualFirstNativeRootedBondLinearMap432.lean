import ActualProtectedRecordRootedLinearCore432

/-! Exact linearity of the original actual finite rootedBond on its
own physical ordered signed path read, never a fitted matrix. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualFirstNativeSignedReadAdd432(A B:Cochain n)(x:Site n)(p:List Step):
    sumSigned (A+B) x p=sumSigned A x p+sumSigned B x p:=by
  induction p generalizing x with
  | nil=>simp [sumSigned]
  | cons s p ih=>cases s <;> simp [sumSigned,stepVal,Pi.add_apply,ih] <;> ring

theorem actualFirstNativeSignedReadScale432(c:ℝ)(A:Cochain n)(x:Site n)(p:List Step):
    sumSigned (c • A) x p=c*sumSigned A x p:=by
  induction p generalizing x with
  | nil=>simp [sumSigned]
  | cons s p ih=>cases s <;> simp [sumSigned,stepVal,Pi.smul_apply,smul_eq_mul,ih] <;> ring

variable {S T J K P:Type}[Fintype S][Fintype T][Fintype J][Fintype K][Fintype P]

theorem actualFirstNativeFrameReadAdd432
    (site:S→Site n)(path:S→S→J→List Step)(w:J→ℝ)(A B:Cochain n)(x:S):
    frameResponse site path w (A+B) x=frameResponse site path w A x+frameResponse site path w B x:=by
  unfold frameResponse
  simp_rw [actualFirstNativeSignedReadAdd432,mul_add,Finset.sum_add_distrib]
  ring

theorem actualFirstNativeFrameReadScale432
    (site:S→Site n)(path:S→S→J→List Step)(w:J→ℝ)(c:ℝ)(A:Cochain n)(x:S):
    frameResponse site path w (c • A) x=c*frameResponse site path w A x:=by
  unfold frameResponse
  simp_rw [actualFirstNativeSignedReadScale432]
  have hh(u:S):(∑o:J,w o*(c*sumSigned A (site x) (path x u o)))=
      c*(∑o:J,w o*sumSigned A (site x) (path x u o)):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    ring
  simp_rw [hh,←Finset.mul_sum]
  ring

theorem actualFirstNativeRootedReadAdd432
    (site:S→Site n)(site':T→Site n)(path:S→S→J→List Step)(path':T→T→K→List Step)
    (w:J→ℝ)(w':K→ℝ)(r:S)(r':T)(left:P→S)(right:P→T)
    (conn:P→List Step)(weight:P→ℝ)(A B:Cochain n):
    rootedBond site site' path path' w w' r r' left right conn weight (A+B)=
      rootedBond site site' path path' w w' r r' left right conn weight A+
      rootedBond site site' path path' w w' r r' left right conn weight B:=by
  unfold rootedBond
  simp_rw [actualFirstNativeFrameReadAdd432,actualFirstNativeSignedReadAdd432]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem actualFirstNativeRootedReadScale432
    (site:S→Site n)(site':T→Site n)(path:S→S→J→List Step)(path':T→T→K→List Step)
    (w:J→ℝ)(w':K→ℝ)(r:S)(r':T)(left:P→S)(right:P→T)
    (conn:P→List Step)(weight:P→ℝ)(c:ℝ)(A:Cochain n):
    rootedBond site site' path path' w w' r r' left right conn weight (c • A)=
      c*rootedBond site site' path path' w w' r r' left right conn weight A:=by
  unfold rootedBond
  simp_rw [actualFirstNativeFrameReadScale432,actualFirstNativeSignedReadScale432]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

variable {N:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]{L JJ:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩

def actualFirstRecordRootedBondLinearMap432(D:ActualFirstProtectedBondRecord432 N (I:=I) L JJ):
    Cochain N.val→ₗ[ℝ]ℝ where
  toFun:=actualFirstRecordRootedBondLinear432 D
  map_add' A B:=actualFirstNativeRootedReadAdd432 _ _ _ _ _ _ _ _ _ _ _ _ A B
  map_smul' c A:=by
    change actualFirstRecordRootedBondLinear432 D (c • A)=c*actualFirstRecordRootedBondLinear432 D A
    exact actualFirstNativeRootedReadScale432 _ _ _ _ _ _ _ _ _ _ _ _ c A

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRecordRootedBondLinearMap432
