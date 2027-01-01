import ChargeLimit.NeutralSelection
import ChargeLimit.SusceptibilityLow

/-! Extract precisely the zero-index part of the second moment at
the integrand. Neither a sector denominator nor an inverse is needed. -/
noncomputable section
open Paper
open scoped Matrix
namespace ChargeLimit.Neutral
open ScalarMass (scalar moment pairsCount)
open Center (undo convertRaw delta)
open Contact (C weighted)
open Finite (IndexWindow MatrixZ letters)
open Sector (Homogeneous charge Degree)
variable {N : ℕ+} {j : ℕ} {X Y : Grassmann N} {p q : Component N}
  {β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {u v : Bool}

open ScalarMass (term)
open Sector (index)

def oppositePair (N : ℕ+) := undo N (half N true * half N false)

lemma halves (N : ℕ+) : half N false * half N true = half N true * half N false := by
  have e : scalar N * half N true = half N true * scalar N := form_commute _ _
  rw [split_scalar,add_mul,mul_add] at e
  exact add_left_cancel e

lemma total (hw : IndexWindow N κ) (β : ℝ) (U : GaugeField (N*2)) :
    density β κ U (scalar N) = (pairsCount N:ℂ) * density β κ U 1 := by
  have e : density β κ U (Susceptibility.wickPower N 1) = 0 := by
    rw [Susceptibility.wickPower,pow_one,split_scalar,map_add,map_add,
      single hw,single hw,add_zero]
  rw [Susceptibility.one,map_sub,map_smul,smul_eq_mul] at e
  exact sub_eq_zero.mp e

lemma middle (hw : IndexWindow N κ) (hi : index U = 0) (β : ℝ) :
    density β κ U (Susceptibility.wickPower N 2) =
      2 * density β κ U (oppositePair N) := by
  rw [Susceptibility.wickPower,pow_two,split_scalar,add_mul,mul_add,mul_add,halves]
  simp only [map_add,like hw hi,zero_add,add_zero,two_mul,oppositePair]

theorem retained (hw : IndexWindow N κ) (hi : index U = 0) (β : ℝ) :
    density β κ U (moment N 2) = (pairsCount N:ℂ)*(pairsCount N-1)/2 *
      density β κ U 1 + density β κ U (oppositePair N) := by
  have e := middle hw hi β
  rw [Susceptibility.two,map_add,map_sub,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul,total hw] at e
  rw [moment,map_smul,smul_eq_mul]
  norm_num [Nat.factorial]
  linear_combination e / 2

end ChargeLimit.Neutral
