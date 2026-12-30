import OsReconstruct
import OsChange
import OsPreserve
import OsBound
import OsMatrix

/-!
# Reconstruction after the ordered cutoff and period limits
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection

theorem from_cutoffs : CutoffClaim := by
  intro L R D c v o b
  exact reconstruct R D (inherit_order R D c v o b)

#print axioms OsReflection.from_cutoffs
end OsReflection
