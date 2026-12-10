import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open scoped BigOperators

namespace OrbitPhase130

-- Bounded test after conditioning on an event, including signed values.
theorem conditional_error (w x y M : ℝ) (hw1 : w ≤ 1)
    (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |w*x + (1-w)*y - x| ≤ 2*M*(1-w) := by
  rw [show w*x + (1-w)*y - x = (1-w)*(y-x) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hw1)]
  have hb : |y-x| ≤ 2*M := by
    calc
      |y-x| ≤ |y| + |x| := abs_sub_le y 0 x |>.trans_eq (by simp)
      _ ≤ 2*M := by linarith
  calc
    (1-w) * |y-x| ≤ (1-w)*(2*M) := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hw1)
    _ = 2*M*(1-w) := by ring

-- Exact arithmetic from the full angular tag; no sign assumptions on entropy differences besides the two bounds.
theorem tagged_coherence (L H chi : ℝ) (hH : H ≤ L) (hchi : 0 ≤ chi)
    (hchiH : chi ≤ H) : 0 ≤ L-H+chi ∧ L-H+chi ≤ L := by
  constructor <;> linarith

theorem coherence_correction (L : ℝ) {ι : Type*} [Fintype ι]
    (w c : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ L) :
    0 ≤ ∑ i, w i * c i ∧ ∑ i, w i * c i ≤ L := by
  constructor
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hc i).1)
  · calc
      ∑ i, w i * c i ≤ ∑ i, w i * L := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hc i).2 (hw i))
      _ = L := by rw [← Finset.sum_mul, hs, one_mul]

-- Two-sided pointwise moment comparison may be summed without assuming factorization.
theorem moment_bracket {ι : Type*} [Fintype ι] (p x y : ι → ℝ) (a b : ℝ)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∀ i, a*x i ≤ y i)
    (h2 : ∀ i, y i ≤ b*x i) :
    a * (∑ i, p i*x i) ≤ ∑ i, p i*y i ∧ ∑ i, p i*y i ≤ b * (∑ i, p i*x i) := by
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by simpa [mul_left_comm] using mul_le_mul_of_nonneg_left (h1 i) (hp i))
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by simpa [mul_left_comm] using mul_le_mul_of_nonneg_left (h2 i) (hp i))

-- Relative entropy identity with a confining potential: arithmetic of (7).
theorem weighted_criterion (H L M s D : ℝ) (hs : 0 < s)
    (hZ : 0 ≤ L) (hD : D = -H + L + M/s) : M ≤ s*(D+H) := by
  have h : M/s ≤ D+H := by linarith
  exact (div_le_iff₀ hs).mp h |>.trans_eq (by ring)

-- Nonnegative screw characters with hard occupation in the equal mixture 0 and antipode.
theorem antipode_hard_moment (m : ℕ) (hm : 0 < m) :
    (1/2 : ℝ)*(0:ℝ)^m+(1/2:ℝ)*2^m = 2^m/2 := by
  rw [zero_pow (Nat.ne_of_gt hm)]
  ring

#print axioms conditional_error
#print axioms tagged_coherence
#print axioms coherence_correction
#print axioms moment_bracket
#print axioms weighted_criterion
#print axioms antipode_hard_moment
end OrbitPhase130
