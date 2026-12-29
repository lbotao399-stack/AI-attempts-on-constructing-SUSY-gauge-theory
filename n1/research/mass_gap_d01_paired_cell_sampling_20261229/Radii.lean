import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CellPairs
set_option maxHeartbeats 1000000


/-!
Keep the pure-face hit estimate separate from the mixed one.
An output scalar with exactly one mass is forbidden regardless
of the number of neutral faces.
-/

theorem neutral_charge {m f : ℕ} (h : (2 * m + 0 * f) % 4 = 0) :
    m = 0 ∨ 2 ≤ m := by omega

theorem rooted_hit {ι κ : Type*}
    (S : Finset ι) (F : Finset κ) (A B : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (mixed : ∀ i ∈ S, x i ≤ A)
    (pure : ∀ j ∈ F, y j ≤ B) :
    (∑ i ∈ S, x i) + (∑ j ∈ F, y j) ≤ S.card * A + F.card * B := by
  have a := Finset.sum_le_sum mixed
  have b := Finset.sum_le_sum pure
  simp only [Finset.sum_const, nsmul_eq_mul] at a b
  exact add_le_add a b

def radiusBound (A c r : ℝ) (l n : ℕ) := A * r ^ min n l * c ^ n

theorem carry_step {A c r v : ℝ} (hr : 0 ≤ r)
    (l n : ℕ) (localBound : v ≤ c * radiusBound A c r l n) :
    (if n < l then r else 1) * v ≤ radiusBound A c r l (n+1) := by
  by_cases h : n < l
  · rw [if_pos h]
    refine (mul_le_mul_of_nonneg_left localBound hr).trans_eq ?_
    unfold radiusBound
    rw [min_eq_left h.le, min_eq_left h, pow_succ, pow_succ]
    ring
  · rw [if_neg h, one_mul]
    refine localBound.trans_eq ?_
    unfold radiusBound
    rw [min_eq_right (le_of_not_gt h), min_eq_right (show l ≤ n+1 by omega), pow_succ]
    ring

theorem simultaneous_growth {ι : Type*} (s : Finset ι)
    (k : ι → ℕ) {L γ n A : ℝ}
    (more : 0 ≤ γ) (price : ∀ i ∈ s, (1 : ℝ) + k i ≤ L ^ k i)
    (reserve : γ * (∑ i ∈ s, L ^ k i) ≤ (A - 1) * n) :
    γ * (∑ i ∈ s, ((1 : ℝ) + k i)) + n ≤ A * n := by
  have h := (mul_le_mul_of_nonneg_left (Finset.sum_le_sum price) more).trans reserve
  linarith

#print axioms Overlap.CellPairs.neutral_charge
#print axioms Overlap.CellPairs.rooted_hit
#print axioms Overlap.CellPairs.radiusBound
#print axioms Overlap.CellPairs.carry_step
#print axioms Overlap.CellPairs.simultaneous_growth

end Overlap.CellPairs
