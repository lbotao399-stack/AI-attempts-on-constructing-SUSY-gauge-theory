import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
namespace InfiniteDiagonalRP

theorem transformed_jacobian (r A B D Z : ℝ)
    (hr : r ≠ 0) (hD : D ≠ 0) (hZ : Z ≠ 0) :
    r^2*((r^2*A)^2-r^4*B)/D*(1/(2*r*Z))
      = r^5*(A^2-B)/(2*D*Z) := by
  field_simp

theorem r_tube_margin :
    (21/100 : ℝ)+(11/10)*(1/10*(3/2)+1/100*(9/4))
      +(121/100)*(1/10+1/100*(3/2)+1/1000*8+1/10000)
      < 6/10 := by norm_num

theorem gauss_error_bound :
    (4*1000000:ℝ)*(4/5)^192/(1/5)
      +2*((4*1000000:ℝ)*(5/7)^128/(2/7))
      < 11/1000000000000 := by norm_num

theorem arithmetic_envelope :
    (3*(23/10000000000 + (61/10)*(2/1000000000000))
      +1/10000000000 + 3*(11/1000000000000))/9
      +1/10000000000000+1/2000000000000
        < (1/100000000:ℝ) := by norm_num

theorem negative_upper :
    (-5362236610544032396816:ℝ)/1000000000000000000000000
      < -5/1000 := by norm_num

#print axioms transformed_jacobian
#print axioms r_tube_margin
#print axioms gauss_error_bound
#print axioms arithmetic_envelope
#print axioms negative_upper
end InfiniteDiagonalRP
