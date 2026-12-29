import Mathlib.Analysis.CStarAlgebra.GelfandDuality
noncomputable section
open Set
namespace XuGap
variable {A:Type} [CStarAlgebra A] (Z:StarSubalgebra ℂ A)
 (hClosed:IsClosed (Z:Set A)) (hComm:∀ x y:Z,x*y=y*x)
/-- A concrete closed star subalgebra with exact commutative multiplication
is a commutative C*-algebra (same norm and operations). -/
def actualClosedAbelianCStar : CommCStarAlgebra Z where
  toCompleteSpace:=hClosed.completeSpace_coe
  norm_mul_self_le x:= CStarRing.norm_star_mul_self (x := (x:A)) |>.symm.le
  mul_comm:=hComm
#print axioms XuGap.actualClosedAbelianCStar
end XuGap
