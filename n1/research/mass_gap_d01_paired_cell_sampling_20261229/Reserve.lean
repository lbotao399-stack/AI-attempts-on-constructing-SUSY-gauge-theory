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
The held plaquettes of the real Wilson startup. The orientation
multiplicity has already been averaged. All prices here exclude z.
-/

theorem failed_price {r t β : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (h : t ≤ r) (hb : β ≤ 1/8) :
    3 * (r^2 / 2) / 4 ≤ r^2 / 2 - β * t * r := by
  have hb' := mul_le_mul_of_nonneg_right hb (mul_nonneg ht hr)
  nlinarith [mul_le_mul_of_nonneg_right h hr]

theorem strong_price {r t β : ℝ} (ht : 0 ≤ t)
    (h : 8 * t ≤ r) (hb : β ≤ 1/8) :
    (r^2 / 2) / 32 ≤ r^2 / 2 - β * t * r - (15/16) * (r^2 / 2) := by
  have hr : 0 ≤ r := by linarith
  have hb' := mul_le_mul_of_nonneg_right hb (mul_nonneg ht hr)
  nlinarith [mul_le_mul_of_nonneg_right h hr]

theorem held_face {r t β : ℝ} (ht : 0 ≤ t)
    (h : t ≤ r) (hb : β ≤ 1/8) (charged : Bool)
    (legal : charged = true → 8 * t ≤ r) :
    t^2 / 64 ≤ r^2 / 2 - β * t * r -
         (if charged then (15/16) * (r^2 / 2) else 0) := by
  have hr := ht.trans h
  have hsq := pow_le_pow_left₀ ht h 2
  cases charged with
  | false =>
    simp only [Bool.false_eq_true, if_false, sub_zero]
    nlinarith [failed_price hr ht h hb]
  | true =>
    simp only [if_true]
    linarith [strong_price ht (legal rfl) hb]

theorem flags_reserve {ι : Type*} (f : Finset ι) (m : ℕ)
    (cost : ι → ℝ) {z t : ℝ} (hz : 0 ≤ z)
    (cover : m ≤ 4 * f.card) (lower : ∀ i ∈ f, t^2 / 64 ≤ cost i) :
    z * m * t^2 / 256 ≤ z * ∑ i ∈ f, cost i := by
  have cnt : (m : ℝ) ≤ 4 * (f.card : ℝ) := by exact_mod_cast cover
  have h := Finset.sum_le_sum lower
  rw [Finset.sum_const, nsmul_eq_mul] at h
  rw [mul_assoc, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hz
  linarith [mul_le_mul_of_nonneg_right cnt (sq_nonneg t)]

theorem tilt_headroom : (17:ℝ) / 8 < (15/16) * 3 * (62/81) := by norm_num

#print axioms Overlap.CellPairs.failed_price
#print axioms Overlap.CellPairs.strong_price
#print axioms Overlap.CellPairs.held_face
#print axioms Overlap.CellPairs.flags_reserve
#print axioms Overlap.CellPairs.tilt_headroom

end Overlap.CellPairs
