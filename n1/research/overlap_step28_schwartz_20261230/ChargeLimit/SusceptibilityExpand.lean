import ChargeLimit.SusceptibilityPair

/-! The three-term action of the full quadratic insertion. The factor
m is the number of charge pairs, exactly six per coarse site. -/
noncomputable section
open Paper
open scoped Matrix
namespace ChargeLimit.Susceptibility
open ScalarMass (scalar moment pairsCount)
open Center (undo convertRaw delta append)
open Contact (C turn)
variable {N : ℕ+} {j : ℕ} {X : Grassmann N} {p q : Component N}

lemma sub_mul (N : ℕ+) (j : ℕ) :
    subtract N j * scalar N = scalar N ^ (j+1) - (j:ℂ) • scalar N ^ j := by
  cases j with
  | zero => simp [subtract]
  | succ i =>
    rw [subtract,_root_.sub_mul,smul_mul_assoc,Nat.add_sub_cancel,← pow_succ,← pow_succ]

lemma half_step (N : ℕ+) (j : ℕ) :
    partialPair (scalar N ^ j) =
      scalar N ^ (j+1) + ((pairsCount N:ℂ)-j) • scalar N ^ j := by
  rw [partial_eq,sub_mul,sub_smul]
  abel

lemma twice (N : ℕ+) (j : ℕ) :
    Center.expand (C N) (scalar N ^ j) =
      partialPair (scalar N ^ j) - (j:ℂ) • partialPair (scalar N ^ (j-1)) := by
  simp only [Center.expand,first,subtract,_root_.sub_mul,smul_mul_assoc,map_sub,map_smul,
    smul_sub,Finset.sum_sub_distrib,partialPair,Finset.smul_sum,smul_smul]
  apply congrArg (_ - ·)
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
    congr 1
    ring

theorem expand (N : ℕ+) (j : ℕ) :
    Center.expand (C N) (scalar N ^ (j+1)) =
      scalar N ^ (j+2) + ((pairsCount N:ℂ)-2*(j+1)) • scalar N ^ (j+1) -
      (((j:ℂ)+1)*(pairsCount N-j)) • scalar N ^ j := by
  rw [twice,Nat.add_sub_cancel,half_step,half_step]
  push_cast
  module

end ChargeLimit.Susceptibility
