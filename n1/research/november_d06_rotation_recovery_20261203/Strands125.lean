import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D06R125Strands

-- In an even total, among three distinct groups not all can have the old half.
theorem third_group (a b c r t : ℕ) (hr : 0 < r)
    (ha : b ≤ a) (hb : c ≤ b) (ht : a+b+c+t=2*r) : c<r := by omega

-- Two largest paired groups have their reduced half bound.
theorem paired_bound (a b r : ℕ) (ha : a≤r) (hb : b≤r) :
    a-1≤r-1 ∧ b-1≤r-1 := by omega

theorem total_after_pair (a b r s : ℕ) (ha : 0<a) (hb : 0<b)
    (ht : a+b+s=2*r) : (a-1)+(b-1)+s=2*(r-1) := by omega

-- Each cyclic window includes the occurrences in four shifted lists.
theorem cyclic_window_count (a b c d s : ℝ) (ha : a=s) (hb : b=s)
    (hc : c=s) (hd : d=s) : a+b+c+d=4*s := by linarith

theorem four_paths (s e l m : ℝ)
    (h : 2*s ≤ (2*l)*m/4+12*e) : s≤l*m/4+6*e := by linarith

theorem spend_cap (a b l m e : ℝ) (he : e≤l)
    (h : a+b≤(m/4)*l+6*e) : min a b ≤ (m/8+3)*l := by
  have hm : 2*min a b ≤ a+b := by linarith [min_le_left a b,min_le_right a b]
  nlinarith

theorem witness_from_failure (a b l m beta delta : ℝ) (hl : 0<l)
    (ha : delta*beta*l<a) (hb : delta*beta*l<b)
    (h : a+b≤(m/4+6)*l) : 8*delta*beta-24 < m := by
  have h0 : (2*delta*beta)*l < (m/4+6)*l := by nlinarith
  by_contra! hn
  have hh : m/4+6 ≤ 2*delta*beta := by linarith
  exact (not_le_of_gt h0) (mul_le_mul_of_nonneg_right hh hl.le)

theorem cold_threshold (a b l m beta : ℝ)
    (hl : 0≤l) (hm : m≤(1921/10000)*beta+1)
    (h : min a b ≤ (m/8+3)*l) :
    min a b ≤ ((240125/10000000)*beta+25/8)*l := by
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ hl
  linarith

theorem open_fraction (s o n_o L : ℝ) :
    ((2*L-n_o)*s+n_o*o)/16 = L*s/8-(s-o)*n_o/16 := by ring

#print axioms third_group
#print axioms paired_bound
#print axioms total_after_pair
#print axioms cyclic_window_count
#print axioms four_paths
#print axioms spend_cap
#print axioms witness_from_failure
#print axioms cold_threshold
#print axioms open_fraction
end D06R125Strands
