import GoT.Lib.Band
import GoT.Lib.Lorentz

/-!
# Lorentz maps and energy bands

A Lorentz map moves the symbol of a smear by the same map on momenta, and on the forward cone the
new energy is at most `c` times the old one, where `Aᴴ A ≤ c`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace ComplexOrder

open Complex Matrix Filter Topology MeasureTheory

namespace GoT.LowLorentz

open PoincareRep

/-- `tr (M P) ≥ 0` for two positive 2 by 2 matrices, in entries. -/
theorem pair_nonneg {m n a b : ℝ} {u z : ℂ} (m0 : 0 ≤ m) (n0 : 0 ≤ n) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (hu : normSq u ≤ m * n) (hz : normSq z ≤ a * b) : 0 ≤ m * a + n * b + 2 * (u * z).re := by
  have h : (2 * (u * z).re) ^ 2 ≤ (m * a + n * b) ^ 2 := by
    have h1 : (u * z).re ^ 2 ≤ normSq u * normSq z := by
      rw [← normSq_mul, normSq_apply]; nlinarith [sq_nonneg (u * z).im]
    have h2 : normSq u * normSq z ≤ (m * n) * (a * b) :=
      mul_le_mul hu hz (normSq_nonneg _) (by positivity)
    nlinarith [sq_nonneg (m * a - n * b)]
  have := abs_le_of_sq_le_sq h (by positivity)
  linarith [(abs_le.mp this).1]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)

end GoT.LowLorentz
