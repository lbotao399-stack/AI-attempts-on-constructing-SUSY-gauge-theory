import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Finite algebra only. These lemmas do not construct the physical transfer
operator, identify a slice mark, or bound its moving-source amplitude. -/
namespace D06R89

theorem splitPower (a b : ℝ) (ha : a ≠ 0) (k l : ℕ) :
    a^k*b^l = a^(k+l)*(b/a)^l := by
  rw [pow_add, div_pow]
  field_simp

theorem bothZeroTerm (k l : ℕ) (hk : k + l ≠ 0) :
    (0:ℝ)^k * 0^l = 0 := by
  rw [← pow_add, zero_pow hk]

theorem geometricFold {R : Type*} [CommRing R] (w : R) (J : ℕ) :
    (1-w) * (∑ j ∈ Finset.range J, w^j) = 1-w^J := by
  induction J with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem foldedNumerator {R : Type*} [CommRing R] (u z v : R) (L J : ℕ)
    (hz : z^J = v) :
    (1-u*z)*(z^L * ∑ j ∈ Finset.range J, (u*z)^j) = z^L*(1-u^J*v) := by
  calc
    _ = z^L * ((1-u*z) * ∑ j ∈ Finset.range J, (u*z)^j) := by ring
    _ = _ := by rw [geometricFold, mul_pow, hz]

theorem endpointBudget (p q x y : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p + q ≤ (p+q*y) + (p*x+q) := by
  linarith [mul_nonneg hp hx, mul_nonneg hq hy]

theorem geometricWeightAtOne (J : ℕ) :
    (∑ j ∈ Finset.range J, (1:ℝ)^j) = J := by simp

theorem maxProduct (a b c d M : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (aM : a ≤ M) (bM : b ≤ M) (cM : c ≤ M) (dM : d ≤ M) :
    (1+a)^2*(1+b)^2*(1+c)^2*(1+d)^2 ≤ (1+M)^8 := by
  have h (v : ℝ) (hv : 0 ≤ v) (hM : v ≤ M) : (1+v)^2 ≤ (1+M)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hM) (show 0 ≤ 2 + M + v by linarith)]
  have hab := mul_le_mul (h a ha aM) (h b hb bM) (sq_nonneg (1+b)) (sq_nonneg (1+M))
  have habc := mul_le_mul hab (h c hc cM) (sq_nonneg (1+c))
      (mul_nonneg (sq_nonneg (1+M)) (sq_nonneg (1+M)))
  have habcd := mul_le_mul habc (h d hd dM) (sq_nonneg (1+d))
      (mul_nonneg (mul_nonneg (sq_nonneg (1+M)) (sq_nonneg (1+M))) (sq_nonneg (1+M)))
  calc
    _ ≤ _ := habcd
    _ = _ := by ring

theorem isingArcLower (x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) :
    x ≤ (x+y)/(1+x*y) := by
  apply (le_div_iff₀ (show 0 < 1+x*y by linarith [mul_nonneg hx hy])).mpr
  nlinarith [mul_nonneg hy (mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ 1+x by linarith))]

theorem rowNormalize (v : ℝ) (hv : 0 ≤ v) :
    (1-v)/(1+v) ≤ 1 := by
  apply (div_le_iff₀ (show 0 < 1+v by linarith)).mpr
  linarith

theorem unitAxisDiagonal :
    (1 - (1:ℚ)/2) - (4*((1:ℚ)/2)^4 - 1/2) = 3/4 := by norm_num

/-- Amplitude/phase separation, the phase factors must be shifted in the inverse DFT. -/
theorem dephasedNumerator {R : Type*} [CommRing R] (u w : R) (J K : ℕ) :
    1-u^J*w^K = (1-u^J)+u^J*((1-w)*∑ j ∈ Finset.range K, w^j) := by
  rw [geometricFold]
  ring

/-- The shifted periodic distance bound follows from the metric triangle receipt. -/
theorem shiftDistance (d shifted L : ℝ) (h : d ≤ shifted+L) (hs : 0 ≤ shifted) :
    max 0 (d-L) ≤ shifted := by
  exact max_le hs (by linarith)

#print axioms dephasedNumerator
#print axioms shiftDistance
#print axioms splitPower
#print axioms bothZeroTerm
#print axioms geometricFold
#print axioms foldedNumerator
#print axioms endpointBudget
#print axioms geometricWeightAtOne
#print axioms maxProduct
#print axioms isingArcLower
#print axioms rowNormalize
#print axioms unitAxisDiagonal
end D06R89
