import PositiveMass.Plus
import PositiveMass.Flux
import PositiveMass.Band

/-! All six ordered leaves on one programme from the five genuinely massless assertions. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact LatticeDag.Ordered
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N n B k : ℕ}
variable {z : ℕ → ℕ → Label → Test → ℂ} {w : Word} {η : ℝ}
open OrderedMass
variable {X : Notes tr} {F H : ℕ → ℕ → Word → ℂ}
variable {tr' : Trajectory} {S : Renormalization tr'} {W : Schwinger} {v : Vacua}
variable {L : Selection D.R → Mixture} {Y : Xi.Auxiliary (keep D.R L)}
variable {E : FieldNodes.Euclid (keep D.R L)} {a : FieldNodes.Names}

structure Five (D X : Notes tr) {L : Selection D.R → Mixture}
    (E : FieldNodes.Euclid (keep D.R L)) (a : FieldNodes.Names) : Prop where
  filled : FilledCellsO (swap D X.R X.z)
  reflection : ReflectionPositiveO (swap D X.R X.z)
  many : ManyFieldsO (swap D X.R X.z)
  words : Energy.Choice (massless tr) → Energy.BoxFlux (keep D.R L) a →
    SeparatedWordsO (keep D.R L) X.R E
  ward : EuclideanWardO (keep D.R L) X.R

def newLimit (h : controls D X) (L : Selection D.R → Mixture) : Selection (carry D) → Mixture :=
  (rebuild (centred_plain h.2) L).limit

def newFields (h : controls D X) (L : Selection D.R → Mixture) :
    LatticeDag.Ordered.Fields (rebuild (centred_plain h.2) L) :=
  orderedFields D X (newLimit h L) X.z

theorem new_contact (h : controls D X) (L : Selection D.R → Mixture) :
    Contact (P := rebuild (centred_plain h.2) L) D (newFields h L) ↔ referenceContact D X :=
  (programme h.1 (newLimit h L)).1.2.2

theorem new_leaves (h : controls D X) (Y : Xi.Auxiliary (keep D.R L)) (b : Five D X E a) :
    LatticeDag.Ordered.Leaves (P := rebuild (centred_plain h.2) L)
      (magnetic D Y (newLimit h L)) D (euclid (centred_plain h.2) E) a (newFields h L) := by
  let u := centred_plain h.2
  let v := centred_ordered h.2
  refine ⟨b.filled,b.reflection,b.many,(programme h.1 (newLimit h L)).1.1,?_,?_⟩
  · intro hc hf
    have hf' : Energy.BoxFlux (keep D.R L) a :=
      flux (P := keep D.R L) (Q := rebuild u L) u.corr.swap rfl hf
    exact ordered_separated u v (E := E) (b.words (energy_choice hc) hf')
  · exact ordered_ward u v b.ward

#print axioms PositiveMass.Five
#print axioms PositiveMass.newLimit
#print axioms PositiveMass.newFields
#print axioms PositiveMass.new_contact
#print axioms PositiveMass.new_leaves

end PositiveMass
end
