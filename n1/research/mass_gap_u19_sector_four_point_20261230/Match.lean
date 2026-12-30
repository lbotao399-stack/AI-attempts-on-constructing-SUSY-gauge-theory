import SectorFourth.Matrices
import SectorFourth.Continuity

/-! The full kernel at every pair of legs in the U01 spin convention. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open scoped Matrix

theorem donor_spin (y : Position) (p q a b : Bool) :
    donorEntry y (spin p a) (spin q b) = if p ≠ q then numerator p a b y else 0 := by
  rw [components]
  cases p <;> cases q <;> cases a <;> cases b <;>
    simp [spin,column0,column1,column2,column3,gammaSpin,numerator,timeEntry,spaceEntry] <;> ring

def donorKernel (y : Frame) (a b : Double Leg) : ℂ :=
  let delta := y (vertex a) - y (vertex b)
  if (leg a).colour = (leg b).colour then
    donorEntry delta (spin (chir a) (leg a).down) (spin (chir b) (leg b).down) /
      (mass2 (physical delta) : ℂ)^2
  else 0

theorem donor_free (y : Frame) : donorKernel y = free y := by
  funext a b
  simp only [donorKernel,donor_spin,physical_mass,free]
  by_cases hc : (leg a).colour = (leg b).colour <;>
    by_cases hp : chir a = chir b <;> simp [hc,hp]

theorem donor_observe (y : Frame) :
    WickData samples (donorKernel y) = euclidean y := by
  rw [donor_free]
  rfl

#print axioms SectorFourth.donor_spin
#print axioms SectorFourth.donorKernel
#print axioms SectorFourth.donor_free
#print axioms SectorFourth.donor_observe

end SectorFourth
end
