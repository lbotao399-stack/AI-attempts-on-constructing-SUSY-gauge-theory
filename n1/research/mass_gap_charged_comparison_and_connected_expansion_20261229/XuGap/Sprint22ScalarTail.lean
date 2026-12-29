import XuGap.Sprint22LocalizedCover
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The ultraviolet tail of the evaluated scalar remainder, in the
physical units and with the four distinct exponents of Scalar (5).
The starting scale t and the physical side d are different variables. -/
noncomputable section
namespace XuGap.Sprint22
open Real Finset

def ratio (L : ℕ) : ℝ := (L : ℝ) ^ (-(11 / 25 : ℝ))

theorem ratio_bounds {L : ℕ} (hL : 1 < L) : 0 < ratio L ∧ ratio L < 1 := by
  have h : (1 : ℝ) < L := by exact_mod_cast hL
  have hl : (0 : ℝ) < L := by linarith
  rw [ratio, rpow_def_of_pos hl]
  exact ⟨exp_pos _, exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (log_pos h) (by norm_num))⟩

/-- Spatial mesh, fourth-order remainder, degree at least two, and
rooted scalar gain, respectively. -/
theorem scalar_balance {L : ℕ} (hL : 1 < L) (s : ℕ) :
    ((L : ℝ) ^ s) ^ 4 *
      (((L : ℝ) ^ (-(9 / 10 : ℝ) * s)) ^ 4 * (L : ℝ) ^ (-(4 / 5 : ℝ) * s)) *
      (L : ℝ) ^ (-(1 / 25 : ℝ) * s) = ratio L ^ s := by
  have hl : (0 : ℝ) < L := by exact_mod_cast (Nat.zero_lt_of_lt hL)
  rw [ratio, ← rpow_natCast (L : ℝ) s, ← rpow_mul_natCast hl.le,
    ← rpow_mul_natCast hl.le, ← rpow_mul_natCast hl.le,
    ← rpow_add hl, ← rpow_add hl, ← rpow_add hl]
  congr 1
  push_cast
  ring

def scalarFactor (L s : ℕ) (T : ℝ) : ℝ :=
  T * (((L : ℝ) ^ (-(9 / 10 : ℝ) * s)) ^ 4 * (L : ℝ) ^ (-(4 / 5 : ℝ) * s))

def scalarBudget (L s : ℕ) (W : ℝ) : ℝ :=
  W * (L : ℝ) ^ (-(1 / 25 : ℝ) * s)

/-- T includes the Taylor constant and the label-radius price.
W includes the common squared radius and the rooted constant in (2). -/
theorem scalar_period_tail {d m L B C : ℕ} [NeZero d] [NeZero m] [NeZero L]
    {T W : ℝ} (hL : 1 < L) (hT : 0 ≤ T) (hW : 0 ≤ W) (t N : ℕ)
    (bill : ℕ → ℝ)
    (h : ∀ s ∈ Ico t N, ∃ F : Layer (d * (m * L ^ s)) (m * L ^ s) B C
      (scalarBudget L s W) (scalarFactor L s T), bill s ≤ F.total) :
    ∑ s ∈ Ico t N, bill s ≤
      coverPrice B C * (m : ℝ) ^ 4 * T * W * (ratio L ^ t / (1 - ratio L)) := by
  let K := coverPrice B C * (m : ℝ) ^ 4 * T * W
  have hP := coverPrice_nonneg B C
  have hk : 0 ≤ K := by unfold K; positivity
  have hr := ratio_bounds hL
  have step : ∀ s ∈ Ico t N, bill s ≤ K * ratio L ^ s := by
    intro s hs
    obtain ⟨F,hF⟩ := h s hs
    refine hF.trans ((F.total_le (Nat.pos_of_ne_zero (NeZero.ne _))).trans_eq ?_)
    rw [← scalar_balance hL s, Nat.cast_mul, Nat.cast_pow, mul_pow]
    unfold K scalarFactor scalarBudget
    ring
  refine (sum_le_sum step).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hr.1.le hr.2) hk

end XuGap.Sprint22
end

#print axioms XuGap.Sprint22.ratio_bounds
#print axioms XuGap.Sprint22.scalar_balance
#print axioms XuGap.Sprint22.scalar_period_tail
