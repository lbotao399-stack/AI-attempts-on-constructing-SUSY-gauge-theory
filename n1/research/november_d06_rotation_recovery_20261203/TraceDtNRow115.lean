import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace D06R115DtNRow

theorem shifted_matrix_difference {R : Type*} [Ring R] (E E' H H' : R) :
    E*H'-H*E' = E*(H'-H)+(E*H-H*E)-H*(E'-E) := by noncomm_ring

theorem relative_cross_only {R : Type*} [Ring R] (A B C D : R)
    (hAC : A*C=C*A) (hBD : B*D=D*B) :
    (A+B)*(C-D)-(C-D)*(A+B) = (B*C-C*B)-(A*D-D*A) := by
  calc
    _ = (A*C-C*A)-(B*D-D*B)+(B*C-C*B)-(A*D-D*A) := by noncomm_ring
    _ = _ := by rw [hAC,hBD]; noncomm_ring

theorem nested_even_difference (fpp fpm fmp fmm fp0 fm0 f0p f0m f00 : ℝ) :
    ((fpp + fpm - 2*fp0) + (fmp+fmm-2*fm0) - 2*(f0p+f0m-2*f00)) =
    ((fpp + fmp - 2*f0p) + (fpm+fmm-2*f0m) - 2*(fp0+fm0-2*f00)) := by ring

theorem paired_null (fpp fpm fmp fmm fp0 fm0 f0p f0m f00 : ℝ)
    (a : fp0=0) (b : fm0=0) (c : f0p=0) (d : f0m=0) (e : f00=0) :
    ((fpp + fpm - 2*fp0) + (fmp+fmm-2*fm0) - 2*(f0p+f0m-2*f00))/4 =
    (fpp+fpm+fmp+fmm)/4 := by rw [a,b,c,d,e]; ring

theorem shifted_scalar_split (α δ l r w : ℝ) :
    α*δ*(l*w*r) = (α*l)*w*(δ*r) := by ring

theorem paired_cs (x y : ℝ) : 2*|x*y| ≤ x^2+y^2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|x|-|y|), sq_abs x, sq_abs y]

theorem row_pair_weight (w x y : ℝ) (hw : 0 ≤ w) :
    2*w*|x*y| ≤ w*(x^2+y^2) := by
  calc
    _ = w*(2*|x*y|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (paired_cs x y) hw

#print axioms shifted_matrix_difference
#print axioms relative_cross_only
#print axioms nested_even_difference
#print axioms paired_null
#print axioms shifted_scalar_split
#print axioms paired_cs
#print axioms row_pair_weight
end D06R115DtNRow
