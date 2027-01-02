import ActualExplicitSelectedScalarBankJan02
import ActualOldStationaryScalarAveragedRJRead432

/-! Actual J physical coefficient and finite label subtype unchanged.
Fresh deterministic geometric price from the literal same signed
based loop read, before fresh selection/fit. This does not assert
byte equality with the untracked historical weight. Source-only. -/
namespace Step17Source.Occupied.ActualExplicitCanonicalScalarBankJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitSelectedScalarBankJan02
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
noncomputable section
variable {N:ℕ+}
variable (U:Paper.GaugeField N) (keepJ:Finset (UnitRootKey N))
variable (cut:Paper.Lattice N)(stride:ℕ)(a:ℝ)
variable (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)

def actualCorrectedJDirectReadJan02(i j:Slot N)
    (k:(explicitJBank U keepJ cut stride a gaugeHs σ).Path i j):
    List (ActualStationaryLink N):=
  actualOldScalarJHCompleteRead432 (fun e=>[e]) keepJ k.val

def actualCorrectedJDirectLengthJan02(i j:Slot N)
    (k:(explicitJBank U keepJ cut stride a gaugeHs σ).Path i j):ℕ:=
  stride*(actualCorrectedJDirectReadJan02 U keepJ cut stride a gaugeHs σ i j k).length

def actualCorrectedJDirectBankJan02:PathMatrix (Slot N) (Slot N):=
  {explicitJBank U keepJ cut stride a gaugeHs σ with
    weight:=fun i j k => Real.exp (a*actualCorrectedJDirectLengthJan02 U keepJ cut stride a gaugeHs σ i j k),
    weight_nonneg:=fun _ _ _=>(Real.exp_pos _).le}

theorem actualCorrectedJDirectCoefficientJan02(i j:Slot N)
    (k:(explicitJBank U keepJ cut stride a gaugeHs σ).Path i j):
    (actualCorrectedJDirectBankJan02 U keepJ cut stride a gaugeHs σ).coef i j k=
      (explicitJBank U keepJ cut stride a gaugeHs σ).coef i j k:=rfl

end
end Step17Source.Occupied.ActualExplicitCanonicalScalarBankJan02
