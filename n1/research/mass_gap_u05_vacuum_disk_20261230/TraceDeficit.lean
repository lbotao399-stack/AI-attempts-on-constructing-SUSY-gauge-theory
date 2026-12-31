import SeaDisk.Stencil
import SeaDisk.Commutator

/-! Exact trace of the eight-hop skew stencil and a volume-order lower bound on the squared complement of overlap. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01
open XuGap.ActualU2GWAlgebra XuGap.ActualU2SpinReality
open TwistedVacuum ThermalWords BoundaryWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {μ ν : Fin 4} {i j : Slot n} {x y : Site n}

theorem spin_trace (U : Config n) (μ : Fin 4) :
    squareSum (stepSpin U μ) = Fintype.card (Slot n) := by
  rw [squareSum,spin_unitary,Matrix.trace_one]
  simp

theorem direction_trace (hn : EvenBox n) (U : Config n) (μ : Fin 4) :
    squareSum (direction U μ) = 2*(Fintype.card (Slot n):ℝ) := by
  rw [direction,(apart_spin hn U μ).minus,squareSum_star,spin_trace,two_mul]

theorem skew_trace (hn : EvenBox n) (U : Config n) :
    squareSum (star (wilsonX U)-wilsonX U) = 8*(Fintype.card (Slot n):ℝ) := by
  rw [← squareSum_star,star_sub,star_star,skew_hops,
    squareSum_sum _ (fun _ _ => apart_directions hn U)]
  simp only [direction_trace hn,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem complement_floor (hn : EvenBox n) (h : gaugeDensity β U ≠ 0) :
    2/199*(Fintype.card (Slot n):ℝ) ≤ squareSum (1-overlap U) := by
  have b := commutator_bound h
  rw [skew_trace hn] at b
  linarith

#print axioms SeaDisk.spin_trace
#print axioms SeaDisk.direction_trace
#print axioms SeaDisk.skew_trace
#print axioms SeaDisk.complement_floor

end SeaDisk
end
