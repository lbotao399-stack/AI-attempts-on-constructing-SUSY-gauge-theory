import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Accounting identities for the two-grid Wilson bound.  The native physical
reflection and pressure inputs are proved in the cited sources, not in this file. -/
namespace D06.Chessboard107

/-- A reflected two-site interval has lower site of the same parity, no assumption that
the outer mesocell side is even. -/
theorem mirror_lower_parity (a x : ℤ) : (2*a-2-x)%2=x%2 := by omega

/-- The thinning factors are for faces (not summed oriented links). -/
theorem thinning (k a b m : ℕ) (h₁ : k ≤ 4*a) (h₂ : a ≤ 24*b) (h₃ : b ≤ 16*m) :
    k ≤ 1536*m := by omega

/-- Simultaneously keep a fixed part of the mesobox mark and the fine event
cost by interpolation of the *same* disseminated logarithm. -/
theorem signed_two_prices (x c C v e t : ℝ) (ht : 0 ≤ t) (hT : t ≤ 1)
    (hc : t*(C+c) = c/2) (hmark : x ≤ -c*v) (hbulk : x ≤ C*v-e) :
    x ≤ -(c/2)*v - t*e := by
  have h₁ := mul_le_mul_of_nonneg_left hmark (sub_nonneg.mpr hT)
  have h₂ := mul_le_mul_of_nonneg_left hbulk ht
  have heq := congrArg (fun y : ℝ => y*v) hc
  nlinarith [h₁,h₂,heq]

/-- The two native marked choices cost one factor each even if the guard read
shares links with the spectral mark within the same mesocell. -/
theorem box_three_choices (a b d r q : ℝ) (ha : a ≤ r) (hb : b ≤ q*r)
    (hd : d ≤ q*r) : a+b+d ≤ (1+2*q)*r := by linarith

/-- Scalar combinatorial overhead is paid only once globally. -/
theorem global_mark_overhead (q : ℝ) (hq : 0 ≤ q) (M : ℕ) :
    (1+2*q)^M ≤ Real.exp ((M:ℝ)*(2*q)) := by
  have h : 1+2*q ≤ Real.exp (2*q) := by linarith [Real.add_one_le_exp (2*q)]
  calc
    _ ≤ (Real.exp (2*q))^M := pow_le_pow_left₀ (by linarith) h M
    _ = _ := (Real.exp_nat_mul (2*q) M).symm

#print axioms mirror_lower_parity
#print axioms thinning
#print axioms signed_two_prices
#print axioms box_three_choices
#print axioms global_mark_overhead
end D06.Chessboard107
