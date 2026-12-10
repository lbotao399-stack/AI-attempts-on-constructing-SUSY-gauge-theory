import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
namespace D06R124Prefix

-- All four true cut positions, on scalar eigenvalue/label data.
theorem base_average (a b c d p q r s : ℝ) :
    (d-(q+2*r+3*s)/4) + (a-(r+2*s+3*p)/4) +
    (b-(s+2*p+3*q)/4) + (c-(p+2*q+3*r)/4)
     = a+b+c+d - (3/2)*(p+q+r+s) := by ring

-- Adjacency of the external four-leaf stars, in the unsigned comparison.
theorem four_star (v a b c d : ℝ) :
    2*v*(a+b+c+d) ≤ 2*(v^2+a^2+b^2+c^2+d^2) := by
  nlinarith [sq_nonneg (v/2-a),sq_nonneg (v/2-b),
    sq_nonneg (v/2-c),sq_nonneg (v/2-d)]

def cm (w : ℚ) : ℚ := (w+1/w)/2-1
theorem two_tube_reserve :
    cm (7127/1000) / cm (7128728/1000000) + cm (102/100) < 9999/10000 := by
  norm_num [cm]

-- For one fixed prefix-weight tuple and one imaginary Cartan axis, lower
-- factors for all earlier spins multiply. The terminal twirl is separate.
theorem positive_tensor_floor (A B a b : ℝ) (ha : 0≤a) (hB : 0≤B)
    (hAa : a≤A) (hBb : b≤B) : a*b≤A*B := by
  calc a*b ≤ a*B := mul_le_mul_of_nonneg_left hBb ha
       _ ≤ A*B := mul_le_mul_of_nonneg_right hAa hB

-- Coercivity of a twirled block really controls the inverse on that block.
theorem coercive_inverse {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (c : ℝ) (hc : 0 ≤ c)
    (h : c*(∑ i ∈ s, x i^2) ≤ ∑ i ∈ s, x i * y i) :
    c^2*(∑ i ∈ s, x i^2) ≤ ∑ i ∈ s, y i^2 := by
  let A := ∑ i ∈ s, x i^2
  let B := ∑ i ∈ s, y i^2
  let D := ∑ i ∈ s, x i * y i
  have ha : 0 ≤ A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hb : 0 ≤ B := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcs : D^2 ≤ A*B := Finset.sum_mul_sq_le_sq_mul_sq s x y
  change c*A ≤ D at h
  change c^2*A ≤ B
  rcases ha.eq_or_lt with hzero | hpos
  · simpa [← hzero] using hb
  · have hs : (c*A)^2 ≤ D^2 := by
      apply pow_le_pow_left₀ (mul_nonneg hc ha) h
    by_contra! hbad
    nlinarith [mul_pos hpos (sub_pos.mpr hbad)]

theorem ward_leak_charge (K H C t l : ℝ) (hk : K≤H+C) (ht : 0≤t)
    (hH : 0≤H) (hl : (3/4)*t ≤ l) :
    (3/4)*t*K ≤ l*H+(3/4)*t*C := by
  nlinarith [mul_nonneg ht (sub_nonneg.mpr hk),mul_nonneg hH (sub_nonneg.mpr hl)]

-- Fixed t also applies to growing j well beyond the small-j Gaussian range.
theorem angular_face_cost : (501/1000:ℚ)*(5/2)<126/100 := by norm_num
theorem residual_summability : (19/1000:ℚ)*(3/4)+1/200< 197/10000 := by norm_num
theorem whole_green_rate (L : ℝ) (h : 196388/100000 < L) :
    3/8 < (1905/10000:ℝ)*(L+(19/1000)/2)-2*(126/100)*(19/1000)^2 := by
  linarith
theorem prior_equal_bin_ceiling (L : ℝ) (h : L < 19642/10000) :
    (1905/10000:ℝ)*L+8*((1905/10000)/8)^2/10 < 3/8 := by linarith

#print axioms base_average
#print axioms four_star
#print axioms two_tube_reserve
#print axioms positive_tensor_floor
#print axioms coercive_inverse
#print axioms ward_leak_charge
#print axioms angular_face_cost
#print axioms residual_summability
#print axioms whole_green_rate
#print axioms prior_equal_bin_ceiling
end D06R124Prefix
