import CoreDense
import PuBlend
import IrEnd

/-! Purity on the compact polynomial algebra. -/
noncomputable section
open GoT
namespace PhysicalSector

theorem extreme {T : Theory} (h : SYM T) : SectorPurity.Extreme T := by
  have seed : MixedVacuum.Seed T :=
    ⟨h.spectrum, h.vacuum_trans, h.field_star, h.field_trans, LocalCore.total_of_sym h⟩
  have scalar : SectorPurity.Scalar T := fun B p => (LocalCommutant.single h B).mp p
  exact SectorPurity.parts_extreme h.vacuum_norm
    (SectorPurity.scalar_parts seed h.vacuum_norm scalar)

#print axioms PhysicalSector.extreme
end PhysicalSector
