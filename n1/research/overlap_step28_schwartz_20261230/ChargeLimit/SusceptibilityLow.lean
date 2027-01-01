import ChargeLimit.SusceptibilityWick

/-! The quadratic and cubic centered powers in the literal algebra.
All constants below are fixed by the original charge matrix. -/
noncomputable section
open Paper
open scoped Matrix
namespace ChargeLimit.Susceptibility
open ScalarMass (scalar moment pairsCount)
open Center (undo convertRaw delta append)
open Contact (C turn)
variable {N : ℕ+} {j : ℕ} {X : Grassmann N} {p q : Component N}

lemma two (N : ℕ+) :
    wickPower N 2 = scalar N ^ 2 - (2*((pairsCount N:ℂ)-1)) • scalar N +
      ((pairsCount N:ℂ)*(pairsCount N-1)) • (1 : Grassmann N) := by
  rw [recurrence N 0,one,base,_root_.sub_mul,smul_mul_assoc,one_mul,pow_two]
  push_cast
  module

lemma three (N : ℕ+) :
    wickPower N 3 = scalar N ^ 3 - (3*((pairsCount N:ℂ)-2)) • scalar N ^ 2 +
      (3*((pairsCount N:ℂ)-1)*(pairsCount N-2)) • scalar N -
      ((pairsCount N:ℂ)*(pairsCount N-1)*(pairsCount N-2)) • (1 : Grassmann N) := by
  rw [recurrence N 1,two,one,add_mul,_root_.sub_mul,smul_mul_assoc,smul_mul_assoc,
    one_mul,← pow_succ,← pow_two]
  push_cast
  module

end ChargeLimit.Susceptibility
