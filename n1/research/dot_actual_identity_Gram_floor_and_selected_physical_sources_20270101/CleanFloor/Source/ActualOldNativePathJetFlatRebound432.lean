import ActualOldNativePathJetDeltaOneRebound432
import XuGap.ActualU1AdjointAlgebraU01

/-! Literal zero-background first jet on the actual positive/inverse
stored path. Additive cochain path sum is not independently fitted. -/
namespace XuGap.ActualNativePathJetPrice851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeSignedRootedPredictor851
  ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldPathJetFlatZero432(X:Link n→Mat2)(x:Site n)(p:List Step):
    pathJet (fun _=>1) X x p 0=1:=by
  induction p generalizing x with
  | nil=>simp [pathJet]
  | cons s p ih=>
    rw [actualOldPathJetConsZero432,ih,mul_one]
    cases s <;> simp [stepJet,fund_one]

def actualOldMatrixAdditiveRead432(X:Link n→Mat2)(x:Site n)(s:Step):Mat2:=
  match s with
  | .inl j=>X (x,j)
  | .inr j=>-X (retreat x j,j)

def actualOldMatrixAdditivePath432(X:Link n→Mat2)(x:Site n)(p:List Step):Mat2:=
  match p with
  | []=>0
  | s::q=>actualOldMatrixAdditiveRead432 X x s+actualOldMatrixAdditivePath432 X (stepEnd x s) q

theorem actualOldStepJetFlatOne432(X:Link n→Mat2)(x:Site n)(s:Step):
    stepJet (fun _=>1) X x s 1=actualOldMatrixAdditiveRead432 X x s:=by
  cases s <;> simp [stepJet,actualOldMatrixAdditiveRead432,fund_one]

theorem actualOldPathJetFlatOne432(X:Link n→Mat2)(x:Site n)(p:List Step):
    pathJet (fun _=>1) X x p 1=actualOldMatrixAdditivePath432 X x p:=by
  induction p generalizing x with
  | nil=>simp [pathJet,actualOldMatrixAdditivePath432]
  | cons s p ih=>
    rw [actualOldPathJetConsOne432,ih,actualOldPathJetFlatZero432,
      actualOldStepJetFlatOne432,mul_one]
    have hs:stepJet (fun _=>1) X x s 0=1:=by cases s <;> simp [stepJet,fund_one]
    rw [hs,one_mul]
    simp [actualOldMatrixAdditivePath432,add_comm]

end
end XuGap.ActualNativePathJetPrice851
#print axioms XuGap.ActualNativePathJetPrice851.actualOldPathJetFlatOne432
