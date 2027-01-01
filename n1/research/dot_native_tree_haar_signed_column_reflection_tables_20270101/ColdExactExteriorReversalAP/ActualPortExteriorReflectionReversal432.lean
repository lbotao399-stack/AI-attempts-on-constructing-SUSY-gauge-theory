import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Data.Complex.Basic

/-! Exact graded reversal of an ordered exterior word. The generators
may be arbitrary linear combinations, including duplicates; no
commutativity or distinctness assumption. This isolates the sign
needed to compare a multiplicative CAR theta with target anti-product. -/
namespace Paper
noncomputable section
open scoped BigOperators
variable {V:Type*}[AddCommGroup V][Module ℂ V]

def actualPortExteriorWord432(xs:List V):ExteriorAlgebra ℂ V:=
  (xs.map (ExteriorAlgebra.ι ℂ)).prod

theorem actualPortExteriorWordAppend432(xs ys:List V):
    actualPortExteriorWord432 (xs++ys)=actualPortExteriorWord432 xs*actualPortExteriorWord432 ys:=by
  simp [actualPortExteriorWord432,List.map_append,List.prod_append]

theorem actualPortExteriorMoveGen432(x:V)(ys:List V):
    actualPortExteriorWord432 ys*ExteriorAlgebra.ι ℂ x=
      ((-1:ℂ)^ys.length) • (ExteriorAlgebra.ι ℂ x*actualPortExteriorWord432 ys):=by
  induction ys with
  | nil=>simp [actualPortExteriorWord432]
  | cons y ys ih=>
    change (ExteriorAlgebra.ι ℂ y*actualPortExteriorWord432 ys)*ExteriorAlgebra.ι ℂ x=
      ((-1:ℂ)^(ys.length+1)) • (ExteriorAlgebra.ι ℂ x*(ExteriorAlgebra.ι ℂ y*actualPortExteriorWord432 ys))
    have h:ExteriorAlgebra.ι ℂ y*ExteriorAlgebra.ι ℂ x= - (ExteriorAlgebra.ι ℂ x*ExteriorAlgebra.ι ℂ y):=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R:=ℂ) y x)
    rw [mul_assoc,ih,Algebra.mul_smul_comm,←mul_assoc,h,neg_mul,mul_assoc,pow_succ]
    simp only [smul_neg,neg_one_smul,mul_neg,neg_smul,mul_one]

def actualPortExteriorReverseSign432:ℕ→ℂ
  | 0=>1
  | n+1=>actualPortExteriorReverseSign432 n*((-1:ℂ)^n)

theorem actualPortExteriorReverse432(xs:List V):
    actualPortExteriorWord432 xs.reverse=
      actualPortExteriorReverseSign432 xs.length • actualPortExteriorWord432 xs:=by
  induction xs with
  | nil=>simp [actualPortExteriorWord432,actualPortExteriorReverseSign432]
  | cons x xs ih=>
    rw [List.reverse_cons,actualPortExteriorWordAppend432,ih]
    simp only [show actualPortExteriorWord432 [x]=ExteriorAlgebra.ι ℂ x by simp [actualPortExteriorWord432]]
    change (actualPortExteriorReverseSign432 xs.length • actualPortExteriorWord432 xs)*
      ExteriorAlgebra.ι ℂ x=actualPortExteriorReverseSign432 (xs.length+1) •
      (ExteriorAlgebra.ι ℂ x*actualPortExteriorWord432 xs)
    rw [Algebra.smul_mul_assoc,actualPortExteriorMoveGen432,smul_smul,actualPortExteriorReverseSign432]
end
end Paper
#print axioms Paper.actualPortExteriorMoveGen432
#print axioms Paper.actualPortExteriorReverse432
