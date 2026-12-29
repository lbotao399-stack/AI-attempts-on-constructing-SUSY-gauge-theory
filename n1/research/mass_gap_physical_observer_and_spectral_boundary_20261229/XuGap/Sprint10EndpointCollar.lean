import XuGap.Sprint10SignedCofactor
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-!
Recover a sharp closed test from a smooth majorant with both exterior
collars charged. The tests and coefficients can be complex and signed.
-/

noncomputable section
namespace XuGap.Sprint10
open Finset Set

variable {ι : Type*}

def outsideEdge (a b δ y : ℝ) : Prop :=
  (a - δ < y ∧ y < a) ∨ (b < y ∧ y < b + δ)

open Classical in
theorem recover_window (s : Finset ι) (c : ι → ℝ) (z : ι → ℂ) (a b δ : ℝ)
    (χ : ℝ → ℝ) (hu : ∀ y, |χ y| ≤ 1)
    (hin : ∀ y, a ≤ y ∧ y ≤ b → χ y = 1)
    (hout : ∀ y, y ≤ a - δ ∨ b + δ ≤ y → χ y = 0) :
    ‖(∑ j ∈ s, if a ≤ c j ∧ c j ≤ b then z j else 0) -
      ∑ j ∈ s, (χ (c j) : ℂ) * z j‖ ≤
      ∑ j ∈ s, if outsideEdge a b δ (c j) then ‖z j‖ else 0 := by
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : a ≤ c j ∧ c j ≤ b
  · rw [if_pos h, hin _ h]
    simp only [Complex.ofReal_one, one_mul, sub_self, norm_zero]
    split <;> positivity
  rw [if_neg h, zero_sub, norm_neg]
  split
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu _)
  · rename_i he
    have h' : c j ≤ a - δ ∨ b + δ ≤ c j := by
      unfold outsideEdge at he
      by_contra! hh
      exact he (or_iff_not_imp_left.mpr fun hl =>
        ⟨lt_of_not_ge (fun hb => h ⟨le_of_not_gt (fun ha => hl ⟨hh.1, ha⟩), hb⟩), hh.2⟩)
    simp [hout _ h']

/-- A nonvanishing weight cannot make an arbitrarily thin transition free. -/
theorem collar_cost (χ d W : ℝ → ℝ) (b δ m : ℝ) (hδ : 0 < δ)
    (hχ : ContinuousOn χ (Icc b (b+δ)))
    (hd : ∀ y ∈ Ioo b (b+δ), HasDerivAt χ (d y) y)
    (hl : χ b = 1) (hr : χ (b+δ) = 0)
    (hw : ∀ y ∈ Ioo b (b+δ), m ≤ W y) :
    ∃ y ∈ Ioo b (b+δ), m / δ ≤ |d y| * W y := by
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope χ d (lt_add_of_pos_right b hδ) hχ hd
  refine ⟨y, hy, ?_⟩
  rw [he, hr, hl, add_sub_cancel_left, zero_sub, abs_div, abs_neg, abs_one, abs_of_pos hδ,
    one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hw y hy) hδ.le

/-- The two charged heights coincide. Erasing one quartet leaves the
other resonant factor in the massless first cofactor. -/
theorem resonant_pair_jump (c p : ℝ) (hc : 0 < c) (hc' : c < 1) (hp : 0 < p) :
    0 < 2 * (1 - c^2) * c^2 * p := by
  have ht : 0 < 1 - c^2 := by nlinarith
  positivity

/-- Uniform separation from zero on a fixed charged collar, normalized by
the spectator product at the center of the resonant chart. -/
theorem resonant_collar_lower (c a p m : ℝ) (ha : 0 ≤ a) (hc : a ≤ c)
    (hc' : c ≤ 1 / 2) (hm : 0 ≤ m) (hp : m ≤ p) :
    (3 / 2 : ℝ) * a^2 * m ≤ 2 * (1 - c^2) * c^2 * p := by
  have hn : 0 ≤ c := ha.trans hc
  have ht : 3 / 2 ≤ 2 * (1 - c^2) := by nlinarith
  have hs : a^2 ≤ c^2 := by nlinarith
  exact mul_le_mul (mul_le_mul ht hs (sq_nonneg a) (by linarith)) hp hm
    (mul_nonneg (by linarith) (sq_nonneg c))

end XuGap.Sprint10
#print axioms XuGap.Sprint10.recover_window
#print axioms XuGap.Sprint10.collar_cost
#print axioms XuGap.Sprint10.resonant_pair_jump
#print axioms XuGap.Sprint10.resonant_collar_lower
