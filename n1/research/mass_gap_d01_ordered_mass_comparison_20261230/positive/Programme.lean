import PositiveMass.Contact
import PositiveMass.Reconstruction
import LatticeDag.Ordered.Root

/-! The exact graph equations, including Xi.MassZero, on one programme. -/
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

def orderedFields (D X : Notes tr) (L : Selection (carry D) → Mixture) (z : Subtraction) :
    LatticeDag.Ordered.Fields (keep (carry D) L) :=
  ⟨carry X,z,carry X,X.z⟩

def referenceContact (D X : Notes tr) : Prop :=
  ContactIsLower (tr := massless tr) D.G D.R D.z X.R X.z

def serves {P : Programme} (D : Notes P.tr) (o : LatticeDag.Ordered.Fields P) : Prop :=
  MassComparisonO o.R o.z (o.notes D) ∧
  MassComparison P.R (tiedScalar P.R D) D ∧
  (Contact D o ↔ ContactIsLower (tr := massless P.tr) D.G D.R D.z (atZero o.R0) o.z0)

theorem serves_of_uniform (L : Selection (carry D) → Mixture)
    (hp : Uniform (wordVal (carry D) (tiedScalar (carry D) D)) (wordVal D.R D.z))
    (ho : Uniform (wordO (carry X) z) (wordO X.R X.z)) :
    serves (P := keep (carry D) L) D (orderedFields D X L z) := by
  refine ⟨?_,hp.mass,fun h => h.zero,fun h => ?_⟩
  · exact Uniform.massO (D := (orderedFields D X L z).notes D) ho
  · exact ⟨(inherit_contact hp ho (G := D.G) h).bounded,h⟩

theorem programme (hp : passes D X) (L : Selection (carry D) → Mixture) :
    serves (P := keep (carry D) L) D (orderedFields D X L X.z) ∧
    serves (P := keep (carry D) L) D (orderedFields D X L (follow X)) :=
  ⟨serves_of_uniform L hp.tied hp.ordered,serves_of_uniform L hp.tied hp.adjusted⟩

theorem auxiliary (hp : passes D.mean (withMeans X)) (L : Selection (carry D) → Mixture)
    (Y : Xi.Auxiliary (keep (carry D) L)) (he : atZero Y.R0 = D.R) : Xi.MassZero Y :=
  massZero_of_near (D := D) he ((centred_plain hp).near tr)

#print axioms PositiveMass.orderedFields
#print axioms PositiveMass.referenceContact
#print axioms PositiveMass.serves
#print axioms PositiveMass.serves_of_uniform
#print axioms PositiveMass.programme
#print axioms PositiveMass.auxiliary

end PositiveMass
end
