import TargetReconstruction.Statements.EnergyOnLattice
import TargetReconstruction.Energy.Slope.Selection
import TargetReconstruction.OpenInputs
import TargetReconstruction.WordInputs

/-!
# The target from the estimates of the partition functions, without a growth estimate

Both theorems are conditional: neither `EnergyInputsNoGrowth` nor `EnergyBoundInputs` has a proof here. What is closed is the selection of the cutoffs, the periods and the coupling (`Energy.selectionNoGrowth`).
-/

namespace TargetReconstruction

/-- The root with an abstract model of the partition functions. -/
theorem rootFromEnergyNoGrowth : RootFromEnergyNoGrowth := rootFromEnergyNoGrowth_of Energy.selectionNoGrowth rootFromWords

/-- The root with the partition functions of the lattice of `Paper.Target`. -/
theorem rootFromEnergyBounds : RootFromEnergyBounds := rootFromEnergyBounds_of Energy.selectionNoGrowth rootFromOpen

/-- **The target from the inputs with the partition functions of its lattice.** Conditional: `EnergyBoundInputs` is not proved. -/
theorem superYangMills_of_energyBoundInputs (I : EnergyBoundInputs) : Paper.SuperYangMills := rootFromEnergyBounds ⟨I⟩

end TargetReconstruction
