import ChargeLimit.SusceptibilityDelta
import ChargeLimit.ScalarMean
import ChargeLimit.WardIntegral

/-! On constant Grassmann polynomials the normalized signed reading
is a complex linear functional. All its values are defined on zero modes. -/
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

lemma input (β : ℝ) (hc : IsCutoff κ) (X : Grassmann N) :
    LatticeWard.Readable β κ (fun _ => X) :=
  LatticeWard.readable β hc (smooth_const X).tame

def state (N : ℕ+) (β : ℝ) (hc : IsCutoff κ) : Grassmann N →ₗ[ℂ] ℂ where
  toFun X := expectation β κ (fun _ => X)
  map_add' X Y := by
    have h := LatticeWard.expect_sub (input β hc X) (input β hc (-Y))
    have e : expectation β κ (fun _ => -Y) = -expectation β κ (fun _ => Y) := by
      simpa only [neg_one_smul,neg_one_mul] using
        LatticeWard.expect_scale β κ (-1) (fun _ => Y)
    simpa only [sub_neg_eq_add,e] using h
  map_smul' z X := LatticeWard.expect_scale β κ z (fun _ => X)

lemma normalized (N : ℕ+) (β : ℝ) (hc : IsCutoff κ) :
    state N β hc 1 = 1 := div_self (Finite.denominator_ne β hc)

lemma measure (N : ℕ+) (β : ℝ) (hc : IsCutoff κ) (j : ℕ) :
    state N β hc (moment N j) = mean N β κ j :=
  (ScalarMass.measure N β hc j).symm

lemma state_power (N : ℕ+) (β : ℝ) (hc : IsCutoff κ) (j : ℕ) :
    state N β hc (scalar N ^ j) = (j.factorial:ℂ) * mean N β κ j := by
  have he := measure N β hc j
  rw [moment,map_smul,smul_eq_mul] at he
  rw [← he,mul_inv_cancel_left₀ (by exact_mod_cast Nat.factorial_ne_zero j : (j.factorial:ℂ) ≠ 0)]

end ChargeLimit.Susceptibility
