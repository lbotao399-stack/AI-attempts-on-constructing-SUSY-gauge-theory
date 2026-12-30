import XuGap.WardDeflatedAverage
import XuGap.WardDeflatedPathwise
import XuGap.WardDeflatedTransfer
import Mathlib.Analysis.Convex.Jensen

/-!
# The eighth root is taken inside the finite path expectation
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

def estimate (q : ℕ) (p : Path I q) := record A q p ^ ((8:ℝ)⁻¹)

def expected (q : ℕ) := ∑ p, probability A q p * estimate A q p

theorem estimate_pos (q : ℕ) (p : Path I q) : 0 < estimate A q p :=
  Real.rpow_pos_of_pos (record_pos _ _ _) _

theorem estimate_power (q : ℕ) (p : Path I q) : estimate A q p ^ 8 = record A q p := by
  unfold estimate
  simpa using Real.rpow_inv_natCast_pow (x := record A q p)
    (record_pos _ _ _).le (by decide : (8:ℕ) ≠ 0)

theorem estimate_lower (q : ℕ) (p : Path I q) : rankValue A q ≤ estimate A q p := by
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (estimate_pos _ _ _).le
  rw [estimate_power,rankValue_power]
  exact path_lower _ _ _

theorem expected_lower (q : ℕ) : rankValue A q ≤ expected A q := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun p =>
    fun _ => mul_le_mul_of_nonneg_left (estimate_lower A q p) (probability_nn A q p)
  rw [← Finset.sum_mul,probability_sum,one_mul] at h
  exact h

theorem expected_nn (q : ℕ) : 0 ≤ expected A q :=
  (rankValue_nn _ _).trans (expected_lower _ _)

theorem jensen (q : ℕ) : expected A q ^ 8 ≤ meanProduct A q := by
  have h := (convexOn_pow (𝕜 := ℝ) 8).map_sum_le
    (w := probability A q) (p := estimate A q) (fun p _ => probability_nn _ _ _)
    (probability_sum A q) (fun p _ => (estimate_pos A q p).le)
  simpa only [smul_eq_mul,expected,meanProduct,estimate_power] using h

theorem expected_upper [Nonempty I] (q : ℕ) :
    expected A q ^ 8 ≤ totalThrough (levels A) q * (q.factorial:ℝ) :=
  (jensen A q).trans (mean_upper A q)

#print axioms XuGap.WardDeflated.estimate
#print axioms XuGap.WardDeflated.expected
#print axioms XuGap.WardDeflated.estimate_pos
#print axioms XuGap.WardDeflated.estimate_power
#print axioms XuGap.WardDeflated.estimate_lower
#print axioms XuGap.WardDeflated.expected_lower
#print axioms XuGap.WardDeflated.expected_nn
#print axioms XuGap.WardDeflated.jensen
#print axioms XuGap.WardDeflated.expected_upper

end XuGap.WardDeflated
