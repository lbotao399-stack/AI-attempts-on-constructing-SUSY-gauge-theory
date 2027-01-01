import ActualFiniteColorPathReadRegistry432

/-! Exact same-list antisymmetric pair geometric label involution.
The artificial sender orientation may change under a coordinate
resolution. Flip only the two actual antiPath branch tags, keep
the identical ordered original A label and numerical physical
reads. Mixed-list pair order never uses this involution. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
noncomputable section
variable {I Read:Type}
variable (A:PathMatrix I I)(r:ActualPathReadRegistry432 A Read)

def actualOldAntiPathGeometricFlip432(i j:I):
    (antiPath A).Path i j≃(antiPath A).Path j i:=
  Equiv.sumComm _ _

theorem actualOldAntiPathGeometricFlipRead432(i j:I)(p:(antiPath A).Path i j):
    r.anti i j p=r.anti j i (actualOldAntiPathGeometricFlip432 A i j p):=by
  cases p <;> rfl

theorem actualOldAntiPathGeometricFlipWeight432(i j:I)(p:(antiPath A).Path i j):
    (antiPath A).weight i j p=(antiPath A).weight j i
      (actualOldAntiPathGeometricFlip432 A i j p):=by
  cases p <;> rfl

theorem actualOldAntiPathGeometricFlipCoeff432(i j:I)(p:(antiPath A).Path i j):
    (antiPath A).coef i j p= -(antiPath A).coef j i
      (actualOldAntiPathGeometricFlip432 A i j p):=by
  cases p <;>
    simp [actualOldAntiPathGeometricFlip432,antiPath,addPath,scalePath,transposePath] <;> ring

theorem actualOldAntiPathGeometricFlipTwice432(i j:I)(p:(antiPath A).Path i j):
    actualOldAntiPathGeometricFlip432 A j i
      (actualOldAntiPathGeometricFlip432 A i j p)=p:=by
  cases p <;> rfl

end
end Step17Source.Occupied.Marked
