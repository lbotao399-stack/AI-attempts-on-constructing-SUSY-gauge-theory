-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Push
import YM.RG.History
import YM.Branch.Covariant

/-!
This audit imports the October submission without changing its definitions.
Each axiom report concerns the exact declaration named below. This file does
not instantiate the nonlinear RG theorem for a Majorana density.
-/

#check YM.RG.StepData.isKernel
#check YM.RG.StepData.push_integral
#check YM.RG.StepData.push_integrable
#check YM.RG.StepData.channel
#check YM.RG.StepData.covary
#check YM.RG.Calendar.blocks_go
#check YM.RG.History.partition_eq

#print axioms YM.RG.StepData.isKernel
#print axioms YM.RG.StepData.push_integral
#print axioms YM.RG.StepData.push_integrable
#print axioms YM.RG.StepData.channel
#print axioms YM.RG.StepData.covary
#print axioms YM.RG.Calendar.blocks_go
#print axioms YM.RG.History.partition_eq
