import RealSmoothClaim
import EnergyExact

/-!
# Spectrum, exact energy laws and smooth realization on one theory
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.Realization

def Exact : Prop :=
  Energy.Exact ∧ Attainable ∧ Smooth ∧ SmoothLaw ∧ Faithful

#print axioms GoT.Realization.Exact
end GoT.Realization
