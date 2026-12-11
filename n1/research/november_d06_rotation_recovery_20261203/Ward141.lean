import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt
namespace D06.R141Ward
theorem mixed_ward (β c : ℝ) : ((3:ℝ)/4)*(β*c/4)=3*β*c/16 := by ring
theorem two_cuts (β x y c : ℝ) (hb : β ≠ 0) :
 -((-(x*x + y*y)/2 + 3*β*c/8) - y*x)/(4*β) - 3*c/32
 = (x+y)^2/(8*β) - 3*c/16 := by field_simp; ring
theorem contact_sum (b c : ℝ) : -(c/16)*(3*b)-(3/16)*c*b= -(3/8)*c*b := by ring
theorem ordered_eom {A : Type*} [Ring A] (d g h : A)
 (hd : d*g=1) (hg : g*d=1) :
 (d+h)*g*(d+h)=d+h+h+h*g*h := by
  simp only [add_mul,mul_add,hd,one_mul,add_assoc,mul_assoc,hg,mul_one]
theorem lag (r v : ℝ) : r-2*(r*v)+r*v*v=r*(1-v)^2 := by ring
theorem lag_nonneg (r v : ℝ) (hr : 0≤r) : 0≤r-2*(r*v)+r*v*v := by
 rw [lag]; positivity
#print axioms mixed_ward
#print axioms two_cuts
#print axioms contact_sum
#print axioms ordered_eom
#print axioms lag
#print axioms lag_nonneg
end D06.R141Ward

namespace D06.R141Ward
/-- Every allowed forward lag dominates its folded reverse arc, without using equality of weights. -/
theorem reverse_le {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) {l n : ℕ}
    (hn : 4*l ≤ n) : q^(n-3*l) ≤ q^l := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show l ≤ n-3*l by omega)
  rw [hk,pow_add]
  exact mul_le_of_le_one_right (pow_nonneg hq l) (pow_le_one₀ hq hq1)

/-- Genuine two-arc bounds for every thermal length and every admissible integer lag. -/
theorem folded_kernel_bounds {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) {l n : ℕ}
    (hn : 4*l ≤ n) :
    (1-q^l)^2*q^l ≤ (1-q^l)^2*(q^l + q^(n-3*l)) ∧
    (1-q^l)^2*(q^l + q^(n-3*l)) ≤ (1-q^l)^2*(2*q^l) := by
  constructor
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hq _)) (sq_nonneg _)
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [two_mul]
    exact add_le_add_right (reverse_le hq hq1 hn) _

#print axioms reverse_le
#print axioms folded_kernel_bounds
end D06.R141Ward
