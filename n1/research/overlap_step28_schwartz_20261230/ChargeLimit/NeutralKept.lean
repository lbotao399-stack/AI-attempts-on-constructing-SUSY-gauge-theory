import ChargeLimit.NeutralFilter

/-! A single unperturbed insertion implements the index restriction.
All its weighted densities are real and nonnegative. -/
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

def kept (N : ℕ+) :=
  ((pairsCount N:ℂ)*(pairsCount N-1)/2) • (1 : Grassmann N) + oppositePair N

theorem filtered (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ)
    (U : GaugeField (N*2)) :
    density β κ U (kept N) = if index U = 0 then (term β κ 2 U:ℂ) else 0 := by
  rw [kept,map_add,map_smul,smul_eq_mul]
  by_cases hi : index U = 0
  · rw [if_pos hi,← density_term β hc,retained hw hi]
  rw [if_neg hi,degree_zero hw (Degree.one 2) hi,oppositePair,off hw hi,mul_zero,add_zero]

lemma zeroth (β : ℝ) (hc : IsCutoff κ) (U : GaugeField (N*2)) :
    density β κ U 1 = term β κ 0 U := by rw [← density_term β hc,ScalarMass.moment_zero]

lemma first (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ) (U : GaugeField (N*2)) :
    term β κ 1 U = (pairsCount N:ℝ) * term β κ 0 U := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,← density_term β hc,← zeroth β hc]
  simpa [moment] using total hw β U

end ChargeLimit.Neutral
