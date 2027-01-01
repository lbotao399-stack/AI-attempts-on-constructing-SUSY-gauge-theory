import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel

/-! Packet211 finite algebra at one common low read P. Bf and Bc are
the actual forward and comparison columns when the physical arrays
are supplied. Their own read inverses are used on the right. This
module does not supply either column, inverse norm, or physical fit. -/
namespace Paper
open Matrix
noncomputable section
open scoped Matrix

variable {I J K:Type*}[Fintype I][Fintype J][DecidableEq I][DecidableEq J][Ring K]

theorem actualPaperSameReadNormalizedColumnDifference432
    (P:Matrix J I K)(Bf Bc:Matrix I J K)(Af Ac:Matrix J J K)
    (hfr:(P*Bf)*Af=1)(hcl:Ac*(P*Bc)=1):
    Bf*Af-Bc*Ac=(1-(Bc*Ac)*P)*(Bf-Bc)*Af:=by
  have hfix:(Bc*Ac)*(P*Bc)=Bc:=by
    rw [Matrix.mul_assoc,hcl,Matrix.mul_one]
  have hx:(1-(Bc*Ac)*P)*(Bf-Bc)=Bf-(Bc*Ac)*(P*Bf):=by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_assoc (Bc*Ac) P Bf,
      Matrix.mul_assoc (Bc*Ac) P Bc,hfix]
    abel
  rw [hx,Matrix.sub_mul,Matrix.mul_assoc,hfr,Matrix.mul_one]

theorem actualPaperSameReadNormalizedColumnZero432
    (P:Matrix J I K)(Bf Bc:Matrix I J K)(Af Ac:Matrix J J K)
    (hfr:(P*Bf)*Af=1)(hcr:(P*Bc)*Ac=1):
    P*(Bf*Af-Bc*Ac)=0:=by
  rw [Matrix.mul_sub,←Matrix.mul_assoc P Bf Af,←Matrix.mul_assoc P Bc Ac,hfr,hcr,sub_self]

end
end Paper
#print axioms Paper.actualPaperSameReadNormalizedColumnDifference432
#print axioms Paper.actualPaperSameReadNormalizedColumnZero432
