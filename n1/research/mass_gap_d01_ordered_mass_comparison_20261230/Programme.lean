import OrderedMass.Bridge
import LatticeDag.Ordered.Root

/-! The fixed scalar of the DAG, the contact statement and both comparison leaves. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact
open LatticeDag.Ordered
variable {P : Programme} {D : Notes P.tr} {o : Fields P} {z : Subtraction}

structure Sources {P : Programme} (D : Notes P.tr) (o : Fields P) (z : Subtraction) : Prop where
  coefficients : CoefficientInput o.R o.z (o.notes D)
  provisional : ContactIsLowerN D.G P.R z o.R o.z
  reference : ContactIsLower (tr := massless P.tr) D.G D.R D.z (atZero o.R0) o.z0

theorem Sources.mass (h : Sources D o z) : MassComparisonO o.R o.z (o.notes D) :=
  h.coefficients.mass

theorem Sources.contact (h : Sources D o z) : Contact D o :=
  ⟨h.coefficients.contact rfl (LatticeMap.vacuumNonzero P) h.provisional h.reference, h.reference⟩

theorem Sources.plain (h : Sources D o z) : MassComparison P.R (tiedScalar P.R D) D :=
  massComparison_of_ordered (D := o.notes D) h.contact.massive h.contact.zero h.mass

theorem together (h : Sources D o z) :
    MassComparisonO o.R o.z (o.notes D) ∧ Contact D o ∧
    MassComparison P.R (tiedScalar P.R D) D :=
  ⟨h.mass,h.contact,h.plain⟩

#print axioms OrderedMass.Sources
#print axioms OrderedMass.Sources.mass
#print axioms OrderedMass.Sources.contact
#print axioms OrderedMass.Sources.plain
#print axioms OrderedMass.together

end OrderedMass
end
