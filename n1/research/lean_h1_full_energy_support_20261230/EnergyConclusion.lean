import EnergySequence
import EnergyBelow
import TheoryConclusion

/-!
# The energy laws and complete smooth approximate point spectrum off the vacuum
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
open XuGap
namespace GoT.Energy

open GoT.Ward GoT.Physical
variable {T : Theory}

theorem full : Exact := by
  refine ⟨support, ?_⟩
  intro T h e he spec u
  have c := calibrated h
  have st := c.2.2.2.2.2.1
  have eq : e = threshold T := le_antisymm
    ((st e he).mp ((spec e he).mpr le_rfl))
    ((spec _ c.1).mp ((st _ c.1).mpr le_rfl))
  rw [eq]
  exact ⟨below h, sequence h⟩

#print axioms GoT.Energy.full
end GoT.Energy
