import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic
namespace TernaryAliasAlgebra
theorem norm_normal : (1:ℚ)^2+1^2+0^2+2^2=6 := by norm_num
theorem angle_cosine : 2*(2:ℚ)^2/6-1=1/3 := by norm_num
theorem transformed_dot (x y w k : ℤ) (h : x+y+2*w=3*k) :
    (x-k)+(y-k)+2*(w-2*k) = -3*k := by
  calc
    _ = x+y+2*w-6*k := by ring
    _ = -3*k := by rw [h]; ring
theorem reflected_norm (x y z w k : ℚ) (h : x+y+2*w=3*k) :
    (x-k)^2+(y-k)^2+z^2+(w-2*k)^2=x^2+y^2+z^2+w^2 := by
  calc
    _ = x^2+y^2+z^2+w^2 - 2*k*(x+y+2*w)+6*k^2 := by ring
    _ = _ := by rw [h]; ring
theorem alias_nonzero : (List.range 2).all (fun j => ((j+1)%3 != 0) && ((2*(j+1))%3 != 0)) = true := by decide
theorem even_flip_linear (x y z : ℚ) :
  (x+y+z)+(x-y-z)+(-x+y-z)+(-x-y+z)=0 := by ring
theorem even_flip_cross (x y : ℚ) :
  x*y+x*(-y)+(-x)*y+(-x)*(-y)=0 := by ring
theorem cubic_swap_flip (x y z : ℚ) : x*y*z + y*(-x)*z=0 := by ring
theorem plane_span_1 (x y : ℚ) : (x+y)+(x-y)=2*x := by ring
theorem plane_span_2 (x y : ℚ) : (x+y)-(x-y)=2*y := by ring
#print axioms norm_normal
#print axioms angle_cosine
#print axioms transformed_dot
#print axioms reflected_norm
#print axioms alias_nonzero
#print axioms even_flip_linear
#print axioms even_flip_cross
#print axioms cubic_swap_flip
#print axioms plane_span_1
#print axioms plane_span_2
end TernaryAliasAlgebra
