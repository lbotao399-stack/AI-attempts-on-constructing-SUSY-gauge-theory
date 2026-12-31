import TargetReconstruction.Auxiliary.Split
import TargetReconstruction.Auxiliary.Integrand
import TargetAuxiliaryPositive.HeatFlow
import TargetAuxiliaryPositive.FlowGram
import TargetAuxiliaryPositive.SymmetriesSeam
import TargetAuxiliaryPositive.HeatSplit
import TargetAuxiliaryPositive.MassBerezinGram
import TargetAuxiliaryPositive.HaarGram

/-!
# Full `TargetReconstruction.AuxiliaryPositive`

Wires all 8 proved clauses of `TargetReconstruction.Statements.AuxiliarySplit` together with
PR `#2440`'s `tameIntegrand`, `fibre_of`, and `auxiliaryPositive_of` to close
`TargetReconstruction.Step05.Fibre` and `TargetReconstruction.AuxiliaryPositive`.
-/

namespace TargetAuxiliaryPositive
open TargetReconstruction TargetReconstruction.Step05

/-- Full Step 5 fibre reflection positivity. -/
theorem fibre_proved : Fibre :=
  fibre_of
    heatFlow_proved
    flowGram_proved
    symmetries_proved
    seamMove_proved
    heatSplit_proved
    massGram_proved
    berezinGram_proved

/-- Full `TargetReconstruction.AuxiliaryPositive` (Step 5 exact part). -/
theorem auxiliaryPositive_proved : AuxiliaryPositive :=
  auxiliaryPositive_of
    fibre_proved
    haarGram_proved
    tameIntegrand

end TargetAuxiliaryPositive
