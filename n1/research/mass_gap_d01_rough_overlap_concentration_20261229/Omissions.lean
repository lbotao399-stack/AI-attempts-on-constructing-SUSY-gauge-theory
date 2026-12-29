import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar and counting consequences of the two-line omission argument. -/
namespace Overlap.Rough

theorem balanced_capacity {m u v l : ℕ} (hs : m = u + v)
    (hl : m ≤ 2*l) (h₁ : u ≤ v+1) (h₂ : v ≤ u+1) :
    u ≤ l ∧ v ≤ l ∧
      (if 2 ≤ u then 1 else 0) + (if 2 ≤ v then 1 else 0) ≤ m-2 := by
  split_ifs <;> omega

theorem even_kernel_split {k p r n : ℕ} (hk : k % 2 = 0)
    (hn : k+p+r = n) (h₁ : r ≤ p) (h₂ : p ≤ r+1) :
    k+2*p = 2*((n+1)/2) ∧ k+2*r = 2*(n/2) := by omega

theorem odd_ordinary_price {d : ℕ} (hd : 4 ≤ d) (even : d % 2 = 0) :
    2*((d-1)/2) = d-2 := by omega

/-- Triangle and multiplicative norm in the two-line Schur reduction. -/
theorem schur_price {a b c d t : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h : a*d ≤ t+b*c) :
    a^2*d^2 ≤ 2*t^2+2*b^2*c^2 := by
  have hs := mul_self_le_mul_self (mul_nonneg ha hd) h
  nlinarith [sq_nonneg (t-b*c)]

/-- The mixed error is estimated by the reverse kernel charge with the
same site weight, even if the kernel does not meet a selection threshold. -/
theorem reverse_charge {m h z x v w r t : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w)
    (hm : m*h*v ≤ 2*t+2*(m*z)*w) (hr : m*z*x ≤ r) :
    m*h*v*x ≤ 2*t*x+2*r*w := by
  have ha := mul_le_mul_of_nonneg_right hm hx
  have hb := mul_le_mul_of_nonneg_right hr hw
  linarith

/-- Leaving out the mate at a repeated positive height costs the
whole-line tail. The frame size does not occur in the inequality. -/
theorem tail_line_exclusion {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (h w : ι → ℝ) (hh : ∀ i ∈ s, 0 ≤ h i) (b : ℝ)
    (hb : ∀ i ∈ s, b ≤ (∑ j ∈ s, w j) - w i) :
    (∑ i ∈ s, h i)*b ≤ ∑ i ∈ s, h i * ∑ j ∈ s.erase i, w j := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hh i hi)
  have he := Finset.sum_erase_add _ w hi
  linarith [hb i hi]

/-- Exterior norm estimate after extracting the tail on either sign.
The sign realizing the tail may be the one with the larger norm. -/
theorem two_sign_tail {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : 0 ≤ y) {m l : ℕ} (hl : l ≤ m) :
    a^(m-l) * b^m * y^l ≤ (a+b)^m * (min a b)^(m-l) * y^l := by
  have h : a*b ≤ (a+b)*min a b := by
    rcases le_total a b with h | h
    · rw [min_eq_left h]
      nlinarith [sq_nonneg a]
    · rw [min_eq_right h]
      nlinarith [sq_nonneg b]
  have hp := pow_le_pow_left₀ (mul_nonneg ha hb) h (m-l)
  have hq := pow_le_pow_left₀ hb (le_add_of_nonneg_left ha : b ≤ a+b) l
  have hr := mul_le_mul hp hq (pow_nonneg hb _)
      (pow_nonneg ((mul_nonneg ha hb).trans h) _)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hy _)
  calc
    _ = (a*b)^(m-l) * b^l := by
      rw [mul_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel hl]
    _ ≤ _ := hr
    _ = _ := by
      rw [mul_pow, mul_right_comm, ← pow_add, Nat.sub_add_cancel hl]

theorem kernel_tail {a b : ℝ} (hb : 0 ≤ b) (ha : b ≤ a)
    {k : ℕ} (hk : 2 ≤ k) : a*b^(k-1) ≤ a^(k-1)*b := by
  have hp := pow_le_pow_left₀ hb ha (k-2)
  have hr := mul_le_mul_of_nonneg_left hp (mul_nonneg (hb.trans ha) hb)
  have he : k-1 = k-2+1 := by omega
  rw [he, pow_succ, pow_succ]
  linarith

/-- Bound the exponent after the single joint Cauchy inequality. -/
theorem retained_slots {n u v j e : ℝ} (hn : 3 ≤ n)
    (hs : u+v = 2*n) (hj : n-2 ≤ j) (he : e*n ≤ 1/1024) :
    (1:ℝ)/256 ≤ ((2+1/64)*j-(u-2)-(v-2)-2*e*(u+v))/2 := by
  have hh : e*(u+v) = e*(2*n) := by rw [hs]
  linarith

#print axioms Overlap.Rough.balanced_capacity
#print axioms Overlap.Rough.even_kernel_split
#print axioms Overlap.Rough.odd_ordinary_price
#print axioms Overlap.Rough.schur_price
#print axioms Overlap.Rough.reverse_charge
#print axioms Overlap.Rough.tail_line_exclusion
#print axioms Overlap.Rough.two_sign_tail
#print axioms Overlap.Rough.kernel_tail
#print axioms Overlap.Rough.retained_slots

end Overlap.Rough
