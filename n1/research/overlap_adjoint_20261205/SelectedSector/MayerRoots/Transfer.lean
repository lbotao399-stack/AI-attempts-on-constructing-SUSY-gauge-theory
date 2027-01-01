import MayerDerivatives.Actual

/-! Pay one polynomial in the diameter of the complete support, regardless of the number of selected factors. A marked order is only paid once. -/
namespace XuGap.MayerRoots
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
open RatioGas (Control volume Bounds attached anchored pointed)
open MayerDerivatives (cost speed)
open SourceWeights (moment)
open scoped Classical
variable {m : ℕ} [NeZero m] {J : Type} {n P N r : ℕ} {o : Site m}
    {A : J → Finset (Site m)} {S : Finset (Site m)} {v : Finset J}
    {α C L : ℝ} {p a : J → ℝ}

def loss (N P r : ℕ) :=
  (cost N)^N * (2*(r:ℝ)+1)^(P*N) * SourceWeights.moment 1 (P*N)

theorem loss_nn (N P r : ℕ) : 0 ≤ loss N P r :=
  mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans (MayerDerivatives.one _)) _) (by positivity))
    (SourceWeights.moment_nn zero_lt_one _)

theorem transport {x : Site m} (hx : x ∈ S) (ho : o ∈ S) (r P : ℕ) :
    (1+(nativeSupDist x o:ℝ))^P ≤ ((2*(r:ℝ)+1)*(1+coverNumber r S))^P := by
  apply pow_le_pow_left₀ (by positivity)
  have e : (nativeSupDist x o : ℝ) ≤ (coverNumber r S:ℝ)*(2*r+1) := by
    exact_mod_cast (cover_span hx ho r).le
  linarith [Nat.cast_nonneg (α:=ℝ) r]

theorem count (v : Finset J) : (v.card:ℝ) ≤ 2^v.card := by
  exact_mod_cast (Nat.lt_two_pow_self (n:=v.card)).le

theorem transfer {k : ℕ} (le : n ≤ N) (b : ∀ i ∈ v, 0 ≤ a i)
    (e : ∀ i ∈ v, a i ≤ cost N*((2*(r:ℝ)+1)*(1+k))^P) :
    (∑ i ∈ v, a i)^n ≤ loss N P r * Real.exp k * (2^N)^v.card := by
  have c := MayerDerivatives.one N
  have d := zero_le_one.trans c
  have h : (∑ i ∈ v, a i) ≤ 2^v.card * (cost N*((2*(r:ℝ)+1)*(1+k))^P) := by
    refine (Finset.sum_le_sum e).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (count _) (by positivity)
  have h₀ : 1 ≤ 2^v.card * (cost N*((2*(r:ℝ)+1)*(1+k))^P) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_mul_of_one_le_of_one_le c (one_le_pow₀
        (one_le_mul_of_one_le_of_one_le (by simp) (by simp))))
  apply ((pow_le_pow_left₀ (Finset.sum_nonneg b) h n).trans (pow_le_pow_right₀ h₀ le)).trans
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm v.card,pow_mul,mul_pow,loss]
  have m := SourceWeights.absorb zero_lt_one (Nat.cast_nonneg (α:=ℝ) k) (P*N)
  rw [one_mul] at m
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left m (by positivity)) (by positivity)) (by positivity)) (le_of_eq (by ring))

end
end XuGap.MayerRoots
#print axioms XuGap.MayerRoots.loss
#print axioms XuGap.MayerRoots.loss_nn
#print axioms XuGap.MayerRoots.transport
#print axioms XuGap.MayerRoots.count
#print axioms XuGap.MayerRoots.transfer
