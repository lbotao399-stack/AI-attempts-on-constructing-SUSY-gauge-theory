import ToVTotal
import SpcEnd

/-! The energy core conclusion and separability follow from the reconstructed norm core. -/
noncomputable section
open GoT GoT.Theory
namespace EuclideanTotal

theorem consequences : Consequences := by
  intro T r b I E d a
  have t := total r b E d a
  exact ⟨t,LocalCore.cyclic r t,SectorSeparable.total t b⟩

#print axioms EuclideanTotal.consequences
end EuclideanTotal
