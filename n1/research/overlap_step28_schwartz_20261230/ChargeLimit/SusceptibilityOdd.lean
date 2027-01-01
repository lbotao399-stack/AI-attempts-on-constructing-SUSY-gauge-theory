import ChargeLimit.SusceptibilityLow
import ChargeLimit.SusceptibilityParity

/-! Two exact moment identities for the massless signed law on the
index window. No lower bound on an individual Pfaffian enters. -/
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

theorem first_mean (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ) :
    mean N β κ 1 = pairsCount N := by
  have he := vanish β hc hw (show Odd 1 by decide)
  rw [one,map_sub,map_smul,smul_eq_mul,normalized,mul_one] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_natCast,← measure N β hc]
  simpa [moment] using sub_eq_zero.mp he

lemma first_state (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ) :
    state N β hc (scalar N) = pairsCount N := by
  simpa [first_mean β hc hw] using state_power N β hc 1

theorem third_mean (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ) :
    mean N β κ 3 = ((pairsCount N:ℝ)-2) *
      (mean N β κ 2 - (pairsCount N:ℝ)*(pairsCount N-1)/3) := by
  have he := vanish β hc hw (show Odd 3 by decide)
  rw [three,map_sub,map_add,map_sub,map_smul,map_smul,map_smul,normalized,
    state_power,state_power,first_state β hc hw] at he
  norm_num [Nat.factorial,smul_eq_mul] at he
  apply Complex.ofReal_injective
  push_cast
  linear_combination he / 6

end ChargeLimit.Susceptibility
