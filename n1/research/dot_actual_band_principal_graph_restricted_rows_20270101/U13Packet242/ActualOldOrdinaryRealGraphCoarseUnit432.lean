import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order
/-! Actual real-momentum graph coarse denominator I+X X† is
positive definite for the true reflected adjoint. No claim
complex-strip invertibility of the augmented physical Gram. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix
open scoped Matrix ComplexOrder
variable {I J:Type*}[Fintype I][Fintype J][DecidableEq I]
theorem actualOldOrdinaryRealGraphCoarseUnit432(X:Matrix I J ℂ):
    (1+X*Xᴴ).PosDef ∧ IsUnit (1+X*Xᴴ).det:=by
  have hP:(1+X*Xᴴ).PosDef:=(Matrix.PosDef.one (R:=ℂ)).add_posSemidef
    (Matrix.posSemidef_self_mul_conjTranspose X)
  exact ⟨hP,(Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit⟩
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryRealGraphCoarseUnit432
