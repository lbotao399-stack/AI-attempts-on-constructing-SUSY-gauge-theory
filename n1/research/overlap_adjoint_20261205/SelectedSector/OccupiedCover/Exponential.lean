import OccupiedCover.DistancePrice

/-! Keep half the old exponent to pay the site count and any fixed moment of the old support and the attached walks. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
variable {A : ℝ} {L H a b : ℕ}

theorem half_price (pa : 0 ≤ A) (large : 2*A*(tileCount H:ℝ) ≤ L) (lp : 0 < L)
    (h : L*b ≤ tileCount H * (L+a)) :
    A*b ≤ A*tileCount H + a/2 := by
  have le : (L:ℝ)*b ≤ (tileCount H:ℝ)*(L+a) := by exact_mod_cast h
  have p : 0 < (L:ℝ) := by exact_mod_cast lp
  apply le_of_mul_le_mul_left _ p
  linarith only [mul_le_mul_of_nonneg_left le pa, mul_le_mul_of_nonneg_right large (Nat.cast_nonneg a)]

def moment (p t : ℕ) := ((t:ℝ)+1)^(p+4)*Real.exp (-(t:ℝ)/2)

theorem moment_nn (p t : ℕ) : 0 ≤ moment p t := by unfold moment; positivity

theorem moments (p : ℕ) : Summable (moment p) := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_pow_mul_exp_neg_nat_mul (p+4) (r := 1/2) (by norm_num))
  refine (h.mul_right (Real.exp (1/2))).congr ?_
  intro t
  simp only [moment, Nat.cast_add,Nat.cast_one,mul_assoc,← Real.exp_add]
  rw [show -((1:ℝ)/2) * (t+1) + 1/2 = -(t:ℝ)/2 by ring]

def rate (A : ℝ) (H p a : ℕ) :=
  Real.exp (A*tileCount H) * (((a:ℝ)+1)^p * Real.exp (-(a:ℝ)/2))

theorem rate_ge (pa : 0 ≤ A) (large : 2*A*(tileCount H:ℝ) ≤ L) (lp : 0 < L)
    (h : L*b ≤ tileCount H * (L+a)) (p : ℕ) :
    Real.exp (A*b) * ((a:ℝ)+1)^p ≤ rate A H p a * Real.exp a := by
  rw [rate,mul_left_comm (Real.exp _),mul_comm (Real.exp (A*b)),mul_assoc,← Real.exp_add,
    ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [half_price pa large lp h])) (by positivity)

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.half_price
#print axioms XuGap.OccupiedCover.moment
#print axioms XuGap.OccupiedCover.moment_nn
#print axioms XuGap.OccupiedCover.moments
#print axioms XuGap.OccupiedCover.rate
#print axioms XuGap.OccupiedCover.rate_ge
