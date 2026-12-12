import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Finite scalar algebra for the incompatibility of an exact blockwise
   exterior-preserving law transport. The disintegration and probability
   arguments are not formalized here. -/
namespace D06ExactExterior163

theorem cross_difference (a b c l m k x x' y y' : ℚ) :
    let F := fun u v => a*u*u + b*v*v + c*u*v + l*u + m*v + k
    F x y + F x' y' - F x y' - F x' y = c*(x-x')*(y-y') := by
  dsimp
  ring

theorem nonzero_bilinear_unbounded (c : ℚ) (hc : c ≠ 0) (B : ℚ) :
    (∃ x y : ℚ, B < c*x*y) ∧ (∃ x y : ℚ, c*x*y < B) := by
  have h : c / c = 1 := div_self hc
  constructor
  · refine ⟨1/c, B+1, ?_⟩
    rw [mul_one_div, h, one_mul]
    linarith
  · refine ⟨1/c, B-1, ?_⟩
    rw [mul_one_div, h, one_mul]
    linarith

theorem bounded_product_density_cross_ratio (m M fxy fx'y' fxy' fx'y : ℚ)
    (hm : 0 < m) (hxy : m ≤ fxy) (hx'y' : m ≤ fx'y')
    (hxy' : m ≤ fxy') (hx'y : m ≤ fx'y)
    (hMxy : fxy ≤ M) (hMx'y' : fx'y' ≤ M) :
    (fxy*fx'y')*m*m ≤ (fx'y*fxy')*M*M := by
  have hM : 0 ≤ M := by linarith
  have hprod1 := mul_le_mul hMxy hMx'y' (by linarith) hM
  have hprod2 := mul_le_mul hx'y hxy' (le_of_lt hm) (by linarith)
  have hmm : 0 ≤ m*m := mul_nonneg (le_of_lt hm) (le_of_lt hm)
  have hMM : 0 ≤ M*M := mul_nonneg hM hM
  calc
    (fxy*fx'y')*m*m = (fxy*fx'y')*(m*m) := by ring
    _ ≤ (M*M)*(m*m) := mul_le_mul_of_nonneg_right hprod1 hmm
    _ = (m*m)*(M*M) := by ring
    _ ≤ (fx'y*fxy')*(M*M) := mul_le_mul_of_nonneg_right hprod2 hMM
    _ = (fx'y*fxy')*M*M := by ring

theorem unprotected_face_count (N : ℕ) (hN : 1 ≤ N) :
    6 * (N^3-1) < 6*N^4 := by
  have hpow : 1 ≤ N^3 := Nat.one_le_pow _ _ hN
  have hbound : N^3 ≤ N^4 := by
    calc
      N^3 = N^3*1 := by simp
      _ ≤ N^3*N := Nat.mul_le_mul_left _ hN
      _ = N^4 := (pow_succ N 3).symm
  omega

#print axioms cross_difference
#print axioms nonzero_bilinear_unbounded
#print axioms bounded_product_density_cross_ratio
#print axioms unprotected_face_count
end D06ExactExterior163
