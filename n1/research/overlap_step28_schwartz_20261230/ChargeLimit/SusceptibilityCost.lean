import ChargeLimit.SusceptibilityOdd

/-! Nonnegativity of the third massless moment gives a lower bound
on the second. In particular it already controls the full volume. -/
noncomputable section
open Paper
open scoped Matrix
namespace ChargeLimit.Susceptibility
open ScalarMass (scalar moment pairsCount)
open Center (undo convertRaw delta append)
open Contact (C turn)
variable {N : ℕ+} {j : ℕ} {X : Grassmann N} {p q : Component N}

open ScalarMass (mean)
open Finite (IndexWindow)
variable {κ : SU2 → ℝ} {β : ℝ}

lemma dimension (N : ℕ+) : 6 ≤ (pairsCount N:ℝ) := by
  rw [rank]
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast N.pos
  exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hn)

theorem lower (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ) :
    (pairsCount N:ℝ)*(pairsCount N-1)/3 ≤ mean N β κ 2 := by
  have h := ScalarMass.mean_nonneg N β hc 3
  rw [third_mean β hc hw] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by linarith [dimension N]))

theorem volume (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ) :
    (pairsCount N:ℝ) ≤ mean N β κ 2 := by
  refine le_trans ?_ (lower β hc hw)
  nlinarith [dimension N]

theorem upper (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ) :
    mean N β κ 3 ≤ mean N β κ 2 * mean N β κ 2 := by
  rw [third_mean β hc hw]
  have hm := dimension N
  have hr : 0 ≤ (pairsCount N:ℝ)-1 := by linarith
  exact mul_le_mul (by linarith [volume β hc hw])
    (sub_le_self _ (by positivity))
    (sub_nonneg.mpr (lower β hc hw)) (ScalarMass.mean_nonneg N β hc 2)

end ChargeLimit.Susceptibility
