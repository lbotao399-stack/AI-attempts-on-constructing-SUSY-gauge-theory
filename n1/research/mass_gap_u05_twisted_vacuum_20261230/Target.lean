import TwistedVacuum.Transfer

/-! The exact existing Energy.TwistBound leaf from common-lift and terminal estimates. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap LatticeDag.Energy
variable {fam : CouplingFamily}

def LocalBounds (S : Disk fam) : Prop :=
  ∀ i, ∀ δ ∈ fam.I, ∃ (q : Scale) (X : ℕ → ℕ → Type)
    (d : ∀ s N, PseudoMetricSpace (X s N)), Nonempty (@Inputs fam X d q S i δ)

theorem twist_bound (S : Disk fam) (h : LocalBounds S) : LatticeDag.Energy.TwistBound S := by
  intro i δ hd ε he
  obtain ⟨q,X,d,⟨w⟩⟩ := h i δ hd
  letI : ∀ s N, PseudoMetricSpace (X s N) := d
  filter_upwards [w.compare ε he] with N hN
  exact (le_abs_self _).trans hN

#print axioms TwistedVacuum.LocalBounds
#print axioms TwistedVacuum.twist_bound

end TwistedVacuum
end
