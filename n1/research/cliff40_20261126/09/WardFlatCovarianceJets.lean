import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Cliff40WardFlatCovarianceJets

-- Ordered inverse identities, no commutation assumption.
theorem inverse_increment {R : Type*} [Ring R] (A B G H : R)
    (hG : G * A = 1) (hH : B * H = 1) :
    H - G = G * (A - B) * H := by
  calc
    _ = (G * A) * H - G * (B * H) := by rw [hG, hH, one_mul, mul_one]
    _ = _ := by noncomm_ring

theorem inverse_mixed {R : Type*} [Ring R] (A G A1 A2 A12 G1 G2 G12 : R)
    (h : G * A = 1)
    (h1 : G1 = -G * A1 * G)
    (h2 : G2 = -G * A2 * G)
    (h12 : A * G12 + A1 * G2 + A2 * G1 + A12 * G = 0) :
    G12 = G * A1 * G * A2 * G + G * A2 * G * A1 * G - G * A12 * G := by
  have m := congrArg (fun x => G * x) h12
  simp only [mul_add, mul_zero, ← mul_assoc, h, one_mul] at m
  rw [h1, h2] at m
  calc
    G12 = (G12 + G * A1 * (-G * A2 * G) + G * A2 * (-G * A1 * G) + G * A12 * G) +
        (G * A1 * G * A2 * G + G * A2 * G * A1 * G - G * A12 * G) := by noncomm_ring
    _ = _ := by rw [m, zero_add]

theorem scaled_first_or_more (t K : ℝ) (n : ℕ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hK : 0 ≤ K) : K * t^(n+1) ≤ K * t := by
  rw [pow_succ]
  have hpow : t^n ≤ 1 := pow_le_one₀ ht ht1
  nlinarith [pow_nonneg ht n, mul_nonneg hK ht, mul_nonneg (sub_nonneg.mpr hpow) (mul_nonneg hK ht)]

theorem row_hit_invoice (n m p : ℝ) (_hn : 0 ≤ n) (hm : 0 ≤ m) (_hp : 0 ≤ p)
    (a b : ℝ) (ha : a ≤ n*p) (hb : b ≤ m*a) : b ≤ m*n*p := by
  calc
    b ≤ m*a := hb
    _ ≤ m*(n*p) := mul_le_mul_of_nonneg_left ha hm
    _ = _ := by ring

#print axioms inverse_increment
#print axioms inverse_mixed
#print axioms scaled_first_or_more
#print axioms row_hit_invoice
end Cliff40WardFlatCovarianceJets
