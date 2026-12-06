import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
namespace QiuBorderlineAlgebra
theorem pair_e2 (a b c d : ℝ) :
    a*b+a*c+a*d+b*c+b*d+c*d=a*b+(a+b)*(c+d)+c*d := by ring
theorem pair_e3 (a b c d : ℝ) :
    a*b*c+a*b*d+a*c*d+b*c*d=(c+d)*(a*b)+(a+b)*(c*d) := by ring
theorem pair_e4 (a b c d : ℝ) : a*b*c*d=(c*d)*(a*b) := by ring
theorem diagonal_product (p v : ℝ) :
    ((p+v)^2/2)*((p-v)^2/2)=((p^2+v^2)-2*v^2)^2/4 := by ring
theorem subtracted_quotient (P T s : ℝ) (hp : P+s ≠ 0) (ht : T+s ≠ 0) :
    (P-T)/((P+s)*(T+s)^2) = -(1/(P+s)-1/(T+s))/(T+s) := by
  field_simp
  ring
theorem axial_j2 (P L : ℝ) : L*(P-L)=L*P-L^2 := by ring
theorem axial_j3 (P L : ℝ) : L^2*(P-2*L)=L^2*P-2*L^3 := by ring
theorem axial_j4 (P L : ℝ) : L^3*(P-3*L)=L^3*P-3*L^4 := by ring
#print axioms pair_e2
#print axioms pair_e3
#print axioms pair_e4
#print axioms diagonal_product
#print axioms subtracted_quotient
#print axioms axial_j2
#print axioms axial_j3
#print axioms axial_j4
end QiuBorderlineAlgebra
