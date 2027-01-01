import ChargeLimit.NeutralMeasure

/-! Identification with one literal pair of opposite subtracted
bilinears, summed over all positions with no exclusions. -/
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

open MeasureTheory Filter
open Minor (fermionic)
open ScalarMass (term_nonneg term_integrable)

def reading (N : ℕ+) (β : ℝ) (κ : SU2 → ℝ) :=
  expectation (N:=N) β κ fun U => literal true U * literal false U

theorem read (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ) :
    (coefficient N β κ : ℂ) = Susceptibility.state N β hc (kept N) := by
  rw [coefficient,Complex.ofReal_div,← integral_complex_ofReal]
  change _ = expectation β κ (fun _ => kept N)
  rw [expectation,Contact.vacuum_eq N β hc]
  change _ = latticeIntegral β κ _ / ((fermionic N β κ:ℂ) * massIntegral N)
  rw [mul_comm (↑(fermionic N β κ):ℂ),← div_div]
  apply congrArg (· / _)
  rw [latticeIntegral,← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  change (weight β κ U : ℂ) = density β κ U (kept N)
  rw [weight_eq β hc hw,filtered β hc hw]
  split <;> simp

theorem measurement (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ) :
    (coefficient N β κ:ℂ) =
      (pairsCount N:ℂ)*(pairsCount N-1)/2 + reading N β κ := by
  rw [read β hc hw,kept,map_add,map_smul,Susceptibility.normalized,smul_eq_mul,mul_one]
  apply congrArg ((pairsCount N:ℂ)*(pairsCount N-1)/2 + ·)
  change expectation β κ (fun _ => oppositePair N) = _
  have he (U : GaugeField (N*2)) : oppositePair N = literal true U * literal false U :=
    separate (by decide) U
  rw [reading]
  exact congrArg _ (funext he)

end ChargeLimit.Neutral
