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
Numerical budget for both forms of the extension. The observation
fraction a is 1 in the trace test and ν for the exterior test.
The old image and matching image losses use separate assumptions.
-/

theorem initial_bound {a ν D r W S K : ℝ}
    (hp : 0 ≤ K)
    (w : a ^ 2 * r ^ 2 / 64 ≤ W)
    (mass : D ^ 2 * W ≤ S)
    (left : ν ^ 2 * S ≤ K ^ 2) :
    ν * a * D * r / 8 ≤ K := by
  have m := mul_le_mul_of_nonneg_left w (sq_nonneg D)
  have n := (mul_le_mul_of_nonneg_left (m.trans mass) (sq_nonneg ν)).trans left
  have upper : (ν * a * D * r / 8) ^ 2 ≤ K ^ 2 := by linarith
  by_contra! h
  nlinarith

theorem matching_loss {ν K N : ℝ}
    (small : ν ^ 2 ≤ 1) (pos : 0 ≤ K)
    (kept : N ^ 2 ≤ (1 - ν ^ 2) * K ^ 2) :
    N ≤ (1 - ν ^ 2 / 2) * K := by
  have pd : 0 ≤ (1 - ν ^ 2 / 2) * K := mul_nonneg (by linarith) pos
  have hsq : N ^ 2 ≤ ((1 - ν ^ 2 / 2) * K) ^ 2 := by
    linarith [sq_nonneg (ν ^ 2 * K)]
  by_contra! h
  nlinarith

theorem added_signal {a ν D r W S K N H F : ℝ}
    (small : ν ^ 2 ≤ 1) (hp : 0 ≤ K) (hr : 0 ≤ r)
    (w : a ^ 2 * r ^ 2 / 64 ≤ W) (mass : D ^ 2 * W ≤ S)
    (left : ν ^ 2 * S ≤ K ^ 2)
    (kept : N ^ 2 ≤ (1 - ν ^ 2) * K ^ 2)
    (wide : 64 * H ≤ ν ^ 3 * a * D) (price : K ≤ N + F + 2 * H * r) :
    ν ^ 3 * a * D * r / 32 ≤ F := by
  have h₁ := initial_bound hp w mass left
  have h₂ := matching_loss small hp kept
  have h₃ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg ν)
  have h₄ := mul_le_mul_of_nonneg_right wide hr
  linarith

theorem rank_payment {G D J R k B t r : ℝ}
    (hd : 0 ≤ D) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hJ : J = t ^ 2) (hR : R = r ^ 2) (hk : k ≤ R) (ratio : G = 2 * D)
    (bound : B ^ 2 ≤ G ^ 2 * (J * (R+k))) :
    B ≤ 4 * t * D * r := by
  subst J R G
  have h := mul_le_mul_of_nonneg_left hk (show 0 ≤ D ^ 2 * t ^ 2 by positivity)
  have ha : B ^ 2 ≤ (4 * t * D * r) ^ 2 := by
    linarith [sq_nonneg (t * D * r)]
  have h₁ : 0 ≤ 4 * t * D * r := by positivity
  by_contra! h₂
  nlinarith

theorem pay_edges (f : ℕ → ℝ) (m : ℕ) {B α : ℝ}
    (hb : 0 ≤ B) (ha : 0 ≤ α)
    (step : ∀ i < m, B * f i ≤ α * f (i+1)) :
    B ^ m * f 0 ≤ α ^ m * f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have a := mul_le_mul_of_nonneg_left (ih (fun i hi ↦ step i (by omega))) hb
    have b := mul_le_mul_of_nonneg_left (step m (by omega)) (pow_nonneg ha m)
    rw [pow_succ, pow_succ]
    linarith

#print axioms Overlap.CellPairs.initial_bound
#print axioms Overlap.CellPairs.matching_loss
#print axioms Overlap.CellPairs.added_signal
#print axioms Overlap.CellPairs.rank_payment
#print axioms Overlap.CellPairs.pay_edges

end Overlap.CellPairs
