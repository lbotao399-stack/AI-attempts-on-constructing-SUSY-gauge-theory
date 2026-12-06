import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic
namespace RationalAliasAlgebra
theorem norm_normal : (1:ℚ)^2+1^2+1^2+5^2=28 := by norm_num
theorem angle_cosine : 2*(5:ℚ)^2/28-1=11/14 := by norm_num
theorem transformed_dot (x y z w k : ℤ) (h : x+y+z+5*w=14*k) :
    (x-k)+(y-k)+(z-k)+5*(w-5*k) = -14*k := by
  calc
    _ = x+y+z+5*w-28*k := by ring
    _ = -14*k := by rw [h]; ring
theorem reflected_norm (x y z w k : ℚ) (h : x+y+z+5*w=14*k) :
    (x-k)^2+(y-k)^2+(z-k)^2+(w-5*k)^2=x^2+y^2+z^2+w^2 := by
  calc
    _ = x^2+y^2+z^2+w^2 - 2*k*(x+y+z+5*w)+28*k^2 := by ring
    _ = _ := by rw [h]; ring
theorem alias_nonzero : (List.range 13).all (fun j => ((j+1)%14 != 0) && ((5*(j+1))%14 != 0)) = true := by decide
theorem span_sign_x (x y z : ℚ) :
    (x+y+z)+(x-y-z)=2*x := by ring
theorem span_sign_y (x y z : ℚ) :
    (x+y+z)+(-x+y-z)=2*y := by ring
theorem span_sign_z (x y z : ℚ) :
    (x+y+z)+(-x-y+z)=2*z := by ring
#print axioms norm_normal
#print axioms angle_cosine
#print axioms transformed_dot
#print axioms reflected_norm
#print axioms alias_nonzero
#print axioms span_sign_x
#print axioms span_sign_y
#print axioms span_sign_z
end RationalAliasAlgebra
