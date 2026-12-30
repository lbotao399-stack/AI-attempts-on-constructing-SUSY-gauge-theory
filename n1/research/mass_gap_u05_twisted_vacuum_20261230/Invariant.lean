import TwistedVacuum.PairChange
import TwistedVacuum.SpinChange
import TwistedVacuum.Continuity
import TwistedVacuum.Model

/-! Invariance and continuity of the full paired fermionic observable. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm

open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}
variable [NeZero n]

omit [NeZero n] in
theorem rebase_action {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℝ A]
    [IsScalarTower ℝ ℂ A] [NormOneClass A] [CompleteSpace A]
    (F : Fermions (Slot n) A) (h : Filled F occupation) (g : Site n → SU2)
    (H : Op n) (u m : ℝ) :
    functional F (gaugeFrame g * H * (gaugeFrame g)ᵀ) u m = functional F H u m := by
  have hr : Filled (rebase F (gaugeFrame g)) occupation :=
    rebase_filled h (by rw [frame_real,frame_in]) (frame_occupied g)
  rw [← functional_eq _ _ hr h H u m,functional,functional,heat,heat,initial_invariant,
    insertion_invariant,quantize_congr]
  rfl

theorem weight_invariant (u m : ℝ) (S : Axes) (g : Site n → SU2) (U : Config n) :
    physicalWeight u m S (gauge S g U) = physicalWeight u m S U := by
  rw [physicalWeight,physicalWeight,comparison,comparison,mixed_gauge]
  exact rebase_action _ (bit_filled occupation) g (mixed S U) u m

theorem physical_auxiliary {u : ℝ} (hu : 0 ≤ u) (m : ℝ) (hn : EvenBox n) :
    Auxiliary (physicalWeight (n := n) u m) := by
  exact ⟨fun S => ⟨weight_cont u m S,weight_invariant u m S⟩,
    fun S a ha => paired_weight hn S a ha hu m⟩

#print axioms TwistedVacuum.rebase_action
#print axioms TwistedVacuum.weight_invariant
#print axioms TwistedVacuum.physical_auxiliary

end TwistedVacuum
end
