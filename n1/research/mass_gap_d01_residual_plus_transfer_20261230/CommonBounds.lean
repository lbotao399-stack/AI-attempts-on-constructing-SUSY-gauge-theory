import MassLift.MeanBounds
import LatticeDag.Root

/-! Use the scalar of the chosen map for all four uniform statements. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}
open LatticeGap.Xi (Auxiliary)
variable {P : Programme} {X : Auxiliary P} {z : Scalar}

theorem comparison_reset (R : Renormalization tr)
    (b : ScalarCentred D) (b' : ScalarCentred (reset D z)) :
    MassComparison R (tiedScalar R D) D ↔
    MassComparison R (tiedScalar R (reset D z)) (reset D z) :=
  (centered_iff R b).trans (centered_iff R b').symm

theorem all_bounds {D : Notes P.tr} (c : OneMap.Renorm X D)
    (g : Grid D) (t : GridTranslation D.raw) (l : FixedReflection D)
    (u : testLinear z) (a : ScalarTranslation (reset D z)) (b : ScalarCentred (reset D z))
    (f : FilledCells (reset D z)) (y : FieldNodes.ManyFields (reset D z))
    (m : MassComparison P.R (tiedScalar P.R (reset D z)) (reset D z)) :
    BoundsLeaves P.R D ∧ FieldNodes.ManyFields D := by
  have e := scalar_invariance g c.linear u c.shift.translation a c.shift.centred b
  exact ⟨⟨g,t,reflection_of_link l c.linear,e.1.mpr f,
    (comparison_reset P.R c.shift.centred b).mpr m⟩, e.2.mpr y⟩

/-- The bounds together with seam translation can be supplied at
the two exact mean values. The reflection statement is first proved
with the chosen scalar, then transferred to the exact mean as well. -/
theorem mean_bounds {D : Notes P.tr} (c : OneMap.Renorm X D)
    (g : Grid D) (s : SeamTranslation D.raw) (l : OriginalReflection D)
    (f : FilledCells D.mean) (y : FieldNodes.ManyFields D.mean)
    (m : MassComparison P.R (mean P.R) D.mean) :
    BoundsLeaves P.R D ∧ FieldNodes.ManyFields D ∧ ReflectionPositive D.mean := by
  have t := raw_grid c.conventions s
  have r := l.positive c.linear
  have e := at_mean g c.linear c.shift.translation c.shift.centred t
  exact ⟨⟨g,t,r,e.1.mpr f,(centered_iff P.R c.shift.centred).mpr m⟩,
    e.2.mpr y,reflection_mean (l.mono fun _ hi => hi.1) r⟩

#print axioms MassLift.comparison_reset
#print axioms MassLift.all_bounds
#print axioms MassLift.mean_bounds

end MassLift
end
