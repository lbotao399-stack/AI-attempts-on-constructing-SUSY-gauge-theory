import PositiveMass.Bundle

/-! Same reconstructed programme, Euclidean data, pair and names in both branches of the graph. -/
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

def graph (h : controls D X) (Y : Xi.Auxiliary (keep D.R L))
    (E : FieldNodes.Euclid (keep D.R L)) (a : FieldNodes.Names) : Prop :=
  let P := rebuild (centred_plain h.2) L
  let Y' : Xi.Auxiliary P := magnetic D Y (newLimit h L)
  let E' := euclid (centred_plain h.2) E
  OneMap.Renorm Y' D ∧ Contact (P := P) D (newFields h L) ∧
  LatticeDag.Ordered.Leaves Y' D E' a (newFields h L) ∧
  LatticeDag.Ordered.PlainLeaves Y' D E' a ∧
  Xi.MassZero Y' ∧ (Xi.TwistedPair Y' ↔ Xi.TwistedPair Y) ∧
  (Xi.PhiIsPlus (keep D.R L) → Xi.PlusField Y') ∧
  (Energy.BoxFlux P a ↔ Energy.BoxFlux (keep D.R L) a)

theorem joined (h : controls D X) (b : Five D X E a) (h₀ : 0 < D.a₀)
    (hr : OneMap.Renorm Y (origin D)) (hc : referenceContact D X) :
    graph h Y E a := by
  let u := centred_plain h.2
  have hR := magnetic_renorm hr (newLimit h L)
  have hC := (new_contact h L).mpr hc
  have hO := new_leaves h Y b
  have hP := plain_of_ordered (P := rebuild u L) hR h₀ hC hO
  refine ⟨hR,hC,hO,hP,hP.massZero,(magnetic_pair D Y (newLimit h L)).2,
    magnetic_field hr h.2,?_,?_⟩
  · exact flux (P := keep D.R L) (Q := rebuild u L) u.corr.swap rfl
  · exact flux (P := rebuild u L) (Q := keep D.R L) u.corr rfl

#print axioms PositiveMass.graph
#print axioms PositiveMass.joined

end PositiveMass
end
