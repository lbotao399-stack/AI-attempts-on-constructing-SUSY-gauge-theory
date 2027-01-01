import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel

noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped Matrix
variable {I:Type*}[Fintype I][DecidableEq I]

/-- Original actual gauge-completion (9.9) has jtail=3.
This finite telescoping algebra is used with actual Gsite, T,
and µ², after actual XRtot=I and PfineRtot=Rfine have been proved.
It makes no invertibility or physical source claim by itself. -/
theorem actualJointCompletionTailThree432
    (G T:Matrix I I ℝ)(m:ℝ)(h:T*G=m • 1):
    (1+T+T^2+T^3)*(G-m • 1)+m • T^3=G:=by
  have h2:T^2*G=m • T:=by
    calc
      _=T*(T*G):=by simp [pow_two,mul_assoc]
      _=m • T:=by rw [h,Matrix.mul_smul,mul_one]
  have h3:T^3*G=m • T^2:=by
    calc
      _=T^2*(T*G):=by rw [pow_succ,mul_assoc]
      _=m • T^2:=by rw [h,Matrix.mul_smul,mul_one]
  rw [mul_sub,add_mul,add_mul,add_mul,one_mul,h,h2,h3,
      Matrix.mul_smul,mul_one]
  simp only [smul_add]
  abel

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualJointCompletionTailThree432
