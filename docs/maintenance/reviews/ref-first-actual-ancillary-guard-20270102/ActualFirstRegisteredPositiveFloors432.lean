import ActualPhysicalRowMatrixRegistration432
import ActualOrdinaryBareUniformRowChoice432
import Step05ActualFirstRawTopWilsonC3C4Initializer432

/-! Exact binding of already chosen physical raw-top row constants
and true soft noise coefficient to selected primary Gram floors.
No refit of measured Gram. The bare row choice is the original
fixed before-L numerical choice and must be the actual one
stored in the input history. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualFiniteSU2OverlapU01
variable (N M:ℕ+)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
 (v:ActualPhysicalRowScalars)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
 (U Ubar:Config (N*2).val)(W:Config M.val)(Q:RegisteredBond M.val→SU2)(R:ℕ)
local notation "X" => registeredFirstInput N M hard soft step v cutF cutN U Ubar W Q R

theorem actualFirstRegisteredPrimaryFloors432
    (κmin:ℝ)(hκ:0<κmin)(hNoise:κmin≤step.κ)(hσ:0≤hard.σfine)
    (hChoice:hard.cdfine=actualBareStageCd432 step.J κmin hard.σfine):
    let d:=actualBareStageCd432 step.J κmin hard.σfine
    0<d ∧ d≤X.cd ∧ κmin≤X.κ :=by
  exact ⟨actualBareStageCdPositive432 step.J κmin hard.σfine hκ hσ,hChoice.ge,hNoise⟩

end Step17Source.Occupied.HardTwo
