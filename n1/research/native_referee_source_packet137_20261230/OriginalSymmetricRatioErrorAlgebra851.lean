import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring.Basic

/-! Literal algebra of original November (10.18)-(10.19) (10.23):
the actual window-column matrix R supplies D=AR-I and C=(R+Rᵀ)/2,
the physical ratio error is E=AC-I. B is the actual full inverse
of A used only for estimates. The source does not symmetrize D. -/
namespace XuGap.OriginalSymmetricRatioErrorAlgebra851
open Matrix
open scoped BigOperators
noncomputable section
variable {G:Type*}[Fintype G][DecidableEq G]

def windowDefect (A R:Matrix G G ℝ):Matrix G G ℝ:=A*R-1
def windowCovariance (R:Matrix G G ℝ):Matrix G G ℝ:=(1/2:ℝ)•(R+Rᵀ)
def physicalRatioError (A R:Matrix G G ℝ):Matrix G G ℝ:=A*windowCovariance R-1

theorem transposeWindowDefectCompanion (A R B:Matrix G G ℝ)
    (hSym:Aᵀ=A)(hAB:A*B=1):
    A*(windowDefect A R)ᵀ*B=A*Rᵀ-1:=by
  unfold windowDefect
  simp only [Matrix.transpose_sub,Matrix.transpose_mul,hSym,Matrix.transpose_one,
    Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
  rw [←Matrix.mul_assoc A Rᵀ A,Matrix.mul_assoc (A*Rᵀ) A B]
  simp only [hAB,Matrix.mul_one]

theorem physicalRatioErrorIdentity (A R B:Matrix G G ℝ)
    (hSym:Aᵀ=A)(hAB:A*B=1):
    physicalRatioError A R=(1/2:ℝ)•(windowDefect A R+A*(windowDefect A R)ᵀ*B):=by
  rw [transposeWindowDefectCompanion A R B hSym hAB]
  unfold physicalRatioError windowCovariance windowDefect
  rw [Matrix.mul_smul,Matrix.mul_add]
  ext i j
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply]
  ring1

theorem physicalMeanResidualIdentity (A R B:Matrix G G ℝ)(j:G→ℝ)
    (hSym:Aᵀ=A)(hAB:A*B=1):
    A *ᵥ (-Rᵀ *ᵥ j)+j=-((A*(windowDefect A R)ᵀ*B) *ᵥ j):=by
  rw [transposeWindowDefectCompanion A R B hSym hAB,Matrix.sub_mulVec,
    Matrix.one_mulVec,Matrix.neg_mulVec,Matrix.mulVec_neg,Matrix.mulVec_mulVec]
  abel

end
end XuGap.OriginalSymmetricRatioErrorAlgebra851
#print axioms XuGap.OriginalSymmetricRatioErrorAlgebra851.transposeWindowDefectCompanion
#print axioms XuGap.OriginalSymmetricRatioErrorAlgebra851.physicalRatioErrorIdentity
#print axioms XuGap.OriginalSymmetricRatioErrorAlgebra851.physicalMeanResidualIdentity
