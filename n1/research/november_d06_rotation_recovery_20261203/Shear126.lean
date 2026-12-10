import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace D06R126Shear

/-- Three complete fields may interfere at an individual physical matrix element. -/
theorem triple_thermal (a b c : ℂ) :
    ‖a+b+c‖^2 ≤ 3*(‖a‖^2+‖b‖^2+‖c‖^2) := by
  have hb : ‖a+b+c‖ ≤ ‖a‖+‖b‖+‖c‖ :=
    le_trans (norm_add_le _ _) (add_le_add (norm_add_le a b) (le_refl ‖c‖))
  have hx := mul_self_le_mul_self (norm_nonneg _) hb
  nlinarith only [hx,sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖b‖-‖c‖)]

/-- Exact contracted Ward difference with symmetric stress labels, arbitrary entries. -/
theorem one_ward (k y z w A ay az aw yy yz yw zz zw ww : ℝ) :
 (y*(k*ay+y*yy+z*yz+w*yw)+z*(k*az+y*yz+z*zz+w*zw)+w*(k*aw+y*yw+z*zw+w*ww)
   -k*(k*A+y*ay+z*az+w*aw)) =
 (y^2*yy+2*y*z*yz+2*y*w*yw+z^2*zz+2*z*w*zw+w^2*ww)-k^2*A := by ring

theorem one_bin_cost {k A B DB : ℝ} (hk : 0 < k) (h : B-k*A=DB) :
    |A| ≤ (|B|+|DB|)/k := by
  apply (le_div_iff₀ hk).mpr
  calc
    |A| * k = |k*A| := by rw [abs_mul, abs_of_pos hk, mul_comm]
    _ = |B-DB| := by rw [← h]; ring_nf
    _ ≤ |B|+|DB| := abs_sub _ _

theorem positive_filter_guard {s x phi : ℝ} (hs : 0 < s) (hx : 0 ≤ x)
    (hc : x ≤ 4*s) (h : (s+x)*phi ≥ 1/2) : s*phi ≥ 1/10 := by
  have hphi : 0 ≤ phi := by
    by_contra! q
    have hpos : 0 < s+x := by linarith
    have hz := mul_neg_of_pos_of_neg hpos q
    linarith
  have hz := mul_le_mul_of_nonneg_right hc hphi
  nlinarith only [h,hz]

#print axioms triple_thermal
#print axioms one_ward
#print axioms one_bin_cost
#print axioms positive_filter_guard
end D06R126Shear
