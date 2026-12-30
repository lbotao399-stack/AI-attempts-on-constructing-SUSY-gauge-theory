import SectorRunning.Sector
import SectorRunning.Finite
import SectorFourth.Bridge

/-! Both original sector predicates follow on exactly the same programme. -/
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
open scoped Classical
variable {M : Mixture}
variable {P : Programme} {tr tr' : Trajectory} {R : Renormalization tr} {R' : Renormalization tr'}

def RunningInput (P : Programme) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∃ B : Batch (P.limit s), Grid s B

theorem grid_running (ha : Approximation) (hp : TwoPoint) (ht : P.Tie)
    (hf : P.FieldOperators) (hl : P.LorentzRestored) (hu : RunningInput P) :
    P.RunningSectors := by
  intro s he D hd
  obtain ⟨B,hB⟩ := hu s he
  exact B.ae ha hp (hf s).2 (hl s he).2.spectrum (ht.continues s)
    (ht.dim s 6) hd (hB.transfer ht)

theorem both (ha : Approximation) (hp : TwoPoint) (hc : Products)
    (ht : P.Tie) (hf : P.FieldOperators) (hl : P.LorentzRestored)
    (hu : RunningInput P) (hv : ShortDistanceInput P) : P.NonfreeSectors :=
  Programme.nonfreeSectors P (grid_running ha hp ht hf hl hu) (grid_cumulant hc ht hf hl hv)

#print axioms SectorRunning.RunningInput
#print axioms SectorRunning.grid_running
#print axioms SectorRunning.both

end SectorRunning
end
