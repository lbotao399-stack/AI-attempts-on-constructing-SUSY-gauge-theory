import TargetAuxiliaryPositive.AuxiliaryPositive
import TargetAuxiliaryPositive.IntegralPositivity

/-!
# Exact-type verification for all `#2440` clauses and `AuxiliaryPositive`
-/

open TargetReconstruction TargetReconstruction.Step05 TargetAuxiliaryPositive

-- Exact-type checks against upstream PR `#2440` (`Statements/AuxiliarySplit.lean` & `Statements/Auxiliary.lean`)
example : HeatFlow := heatFlow_proved
example : MatrixFlow := matrixFlow_proved
example : FlowGram := flowGram_proved
example : Symmetries := symmetries_proved
example : SeamMove := seamMove_proved
example : HeatSplit := heatSplit_proved
example : MassGram := massGram_proved
example : BerezinGram := berezinGram_proved
example : HaarGram := haarGram_proved
example : TameIntegrand := tameIntegrand
example : Fibre := fibre_proved
example : AuxiliaryPositive := auxiliaryPositive_proved
