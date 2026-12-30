import SectorRunning.Conclusion
import SectorFourth.Result

/-! A conditional reduction of both nonfree nodes on the same programme. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth

def Claim : Prop :=
  ∀ P : Programme, Approximation → TwoPoint → Products → P.Tie → P.FieldOperators →
    P.LorentzRestored → RunningInput P → ShortDistanceInput P → P.NonfreeSectors

theorem verified : Claim :=
  fun _ ha hp hc ht hf hl hu hv => both ha hp hc ht hf hl hu hv

#print axioms SectorRunning.Claim
#print axioms SectorRunning.verified

end SectorRunning
end
