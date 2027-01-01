import ChargeLimit.SusceptibilityExpand

/-! Exact centered-to-literal recurrence including repeated components.
This algebraic identity does not require the index window. -/
noncomputable section
open Paper
open scoped Matrix
namespace ChargeLimit.Susceptibility
open ScalarMass (scalar moment pairsCount)
open Center (undo convertRaw delta append)
open Contact (C turn)
variable {N : ℕ+} {j : ℕ} {X : Grassmann N} {p q : Component N}

def wickPower (N : ℕ+) (j : ℕ) := undo N (scalar N ^ j)

lemma base (N : ℕ+) : wickPower N 0 = 1 := by
  rw [wickPower,pow_zero,undo,Contact.wick_unit]

lemma top (N : ℕ+) (j : ℕ) :
    wickPower N j * scalar N = undo N (Center.expand (C N) (scalar N ^ j)) := by
  have h := Center.expansion (C N) (wickPower N j)
  rw [wickPower,Center.invert] at h
  rw [← h,Center.inverse]
  rfl

lemma one (N : ℕ+) : wickPower N 1 = scalar N - (pairsCount N:ℂ) • 1 := by
  have e := top N 0
  rw [base,one_mul,twice,Nat.cast_zero,zero_smul,sub_zero,half_step,Nat.cast_zero,sub_zero,
    map_add,map_smul] at e
  change scalar N = wickPower N 1 + (pairsCount N:ℂ) • wickPower N 0 at e
  rw [base] at e
  exact eq_sub_of_add_eq e.symm

theorem recurrence (N : ℕ+) (j : ℕ) :
    wickPower N (j+2) = wickPower N (j+1) * scalar N -
      ((pairsCount N:ℂ)-2*(j+1)) • wickPower N (j+1) +
      (((j:ℂ)+1)*(pairsCount N-j)) • wickPower N j := by
  rw [top,expand,map_sub,map_add,map_smul,map_smul]
  unfold wickPower
  abel

end ChargeLimit.Susceptibility
