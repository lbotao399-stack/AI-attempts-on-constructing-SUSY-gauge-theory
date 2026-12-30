import TwistedVacuum.Invariant
import TwistedVacuum.Pasting

/-! Gauge invariance of the imaginary part on the full integration domain. -/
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
theorem continuous_value {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (F : Fermions (Slot n) A) (u m : ℝ) :
    Continuous (fun H => value F H u m) := by
  have hq : Continuous (quantize F) := by
    unfold quantize
    refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
    exact (continuous_id.matrix_elem i j).smul continuous_const
  have he : Continuous (exponential (A := A)) := NormedSpace.exp_continuous
  exact F.vacuum.continuous.comp
    ((continuous_const.mul (he.comp (hq.const_smul u))).mul continuous_const)

theorem z_cont (u m : ℝ) (S : Axes) : Continuous (zWeight (n := n) u m S) :=
  (continuous_value (bitFermions occupation) u m).comp (mixed_cont S)

omit [NeZero n] in
theorem complex_rebase {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℝ A]
    [IsScalarTower ℝ ℂ A] [NormOneClass A] [CompleteSpace A]
    (F : Fermions (Slot n) A) (h : Filled F occupation) (g : Site n → SU2)
    (H : Op n) (u m : ℝ) :
    value F (gaugeFrame g * H * (gaugeFrame g)ᵀ) u m = value F H u m := by
  have hr : Filled (rebase F (gaugeFrame g)) occupation :=
    rebase_filled h (by rw [frame_real,frame_in]) (frame_occupied g)
  rw [← value_eq _ _ hr h H u m,value,value,heat,heat,initial_invariant,
    insertion_invariant,quantize_congr]
  rfl

theorem z_invariant (u m : ℝ) (S : Axes) (g : Site n → SU2) (U : Config n) :
    zWeight u m S (gauge S g U) = zWeight u m S U := by
  rw [zWeight,zWeight,mixed_gauge]
  exact complex_rebase _ (bit_filled occupation) g (mixed S U) u m


theorem im_observable (u m : ℝ) (S : Axes) :
    GaugeObservable (n := n) S (fun U => (zWeight u m S U).im) :=
  ⟨Complex.continuous_im.comp (z_cont u m S),fun g U => congrArg Complex.im (z_invariant u m S g U)⟩

#print axioms TwistedVacuum.continuous_value
#print axioms TwistedVacuum.z_cont
#print axioms TwistedVacuum.complex_rebase
#print axioms TwistedVacuum.z_invariant
#print axioms TwistedVacuum.im_observable

end TwistedVacuum
end
