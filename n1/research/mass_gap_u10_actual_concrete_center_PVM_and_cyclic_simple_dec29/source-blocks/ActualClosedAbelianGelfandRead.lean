import XuGap.ActualClosedAbelianCStar
import XuGap.ActualCenterGelfandReadGeneric
noncomputable section
open Set
namespace XuGap
variable {A:Type} [CStarAlgebra A] (Z:StarSubalgebra ℂ A)
 (hClosed:IsClosed (Z:Set A)) (hComm:∀ x y:Z,x*y=y*x)
def actualClosedAbelianGelfandRead :=
  letI:CommCStarAlgebra Z:=actualClosedAbelianCStar Z hClosed hComm
  actualCenterGelfandReadGeneric (@gelfandStarTransform Z (actualClosedAbelianCStar Z hClosed hComm)) Z.subtype
#print axioms XuGap.actualClosedAbelianGelfandRead
end XuGap
