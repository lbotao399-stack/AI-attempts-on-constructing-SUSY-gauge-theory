import RealSmooth
import RealFaithful
import RealExact
import EnergyConclusion

/-!
# Original spectrum and the exact cone of realizable energy measures
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.Realization

theorem full : Exact := ⟨Energy.full,attainable,smooth,smooth_law,faithful⟩

#print axioms GoT.Realization.full
end GoT.Realization
