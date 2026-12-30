import MassLift.Joint

/-! Equivalent tests for transferring the residual-mass insertion. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory}
open LatticeGap.Xi (Auxiliary SepA tests corrA plusRaw plusSmear plusA PlusInA)
open LatticeDag.Xi (Tiny MassZero corr0 field0 PlusIn0 tiny_of_iterLim)
variable {P : Programme} {X : Auxiliary P} {D : Notes P.tr}
open LatticeGap.Xi (IterLim)
open LatticeDag.OneMap (Fam fam plusFam CarriesPlus)
variable {s : Selection P.R} {E : FieldNodes.Euclid P}

/-- Each form uses the same normalized sources and the same ordered filter.
The word comparison is assumed only in the direction from tests to words. -/
theorem sampled_iff (fr : FieldNodes.FreeLimit P E) (c : CarriesPlus X)
    (b : FixedReadings P) (o : ∀ s, Ordinary X s) :
    MassZero X ↔ Sampled X :=
  ⟨fun h => (pairs_necessary c h).sample fr,
    fun a => close_mass (both_directions fr c o a).close b o⟩

theorem pair_iff (fr : FieldNodes.FreeLimit P E) (c : CarriesPlus X)
    (b : FixedReadings P) (o : ∀ s, Ordinary X s) :
    MassZero X ↔ PairTest X :=
  ⟨pairs_necessary c, fun t => (sampled_iff fr c b o).2 (t.sample fr)⟩

theorem direction_iff (fr : FieldNodes.FreeLimit P E) (c : CarriesPlus X)
    (b : FixedReadings P) (o : ∀ s, Ordinary X s) :
    MassZero X ↔ Directions X :=
  ⟨fun h => both_directions fr c o ((sampled_iff fr c b o).1 h),
    fun dir => close_mass dir.close b o⟩

theorem close_iff (fr : FieldNodes.FreeLimit P E) (c : CarriesPlus X)
    (b : FixedReadings P) (o : ∀ s, Ordinary X s) :
    MassZero X ↔ CloseSolutions X :=
  ⟨fun h => ((direction_iff fr c b o).1 h).close, fun m => close_mass m b o⟩

#print axioms MassLift.sampled_iff
#print axioms MassLift.pair_iff
#print axioms MassLift.direction_iff
#print axioms MassLift.close_iff

end MassLift
end
