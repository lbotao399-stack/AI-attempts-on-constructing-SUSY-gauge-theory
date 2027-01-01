import ChargeLimit.SusceptibilityParity

/-! A monic triangular change of basis at every order. The first
index counts centered powers, the second literal powers. -/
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

theorem shift (N : ℕ+) (j : ℕ) :
    wickPower N (j+1) = wickPower N j * scalar N -
      ((pairsCount N:ℂ)-2*j) • wickPower N j +
      ((j:ℂ)*(pairsCount N-j+1)) • wickPower N (j-1) := by
  cases j with
  | zero => simp [base,one]
  | succ i =>
    rw [recurrence N i,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,
      show (pairsCount N:ℂ)-(i+1)+1 = pairsCount N-i by ring]

def entry (N : ℕ+) (β : ℝ) (hc : IsCutoff κ) (j t : ℕ) :=
  (state N β hc (wickPower N j * scalar N ^ t)).re

lemma initial (N : ℕ+) (β : ℝ) (hc : IsCutoff κ) (t : ℕ) :
    entry N β hc 0 t = (t.factorial:ℝ) * mean N β κ t := by
  rw [entry,base,one_mul,state_power]
  norm_cast

theorem step (N : ℕ+) (β : ℝ) (hc : IsCutoff κ) (j t : ℕ) :
    entry N β hc (j+1) t =
      entry N β hc j (t+1) - ((pairsCount N:ℝ)-2*j) * entry N β hc j t +
      ((j:ℝ)*(pairsCount N-j+1)) * entry N β hc (j-1) t := by
  unfold entry
  rw [shift,add_mul,_root_.sub_mul,smul_mul_assoc,smul_mul_assoc,mul_assoc,
    ← pow_succ',map_add,map_sub,map_smul,map_smul]
  simp [Complex.mul_re,Complex.mul_im,smul_eq_mul]

lemma odd_entry (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ) (hj : Odd j) :
    entry N β hc j 0 = 0 := by
  rw [entry,pow_zero,mul_one,vanish β hc hw hj,Complex.zero_re]

end ChargeLimit.Susceptibility
