import PairedWords.Covariance
import PairedWords.Measured

/-! The exact paired comparison integral for arbitrary positive-half CAR polynomials. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}
variable {J K : Type} [Fintype J] [Fintype K]
variable [NeZero n]

structure Admitted (P : Poly n a J) : Prop where
  inside : P.Inside
  bounded : P.Regular
  invariant : P.Invariant

theorem nonnegative {P : Poly n a J} (hp : Admitted P) (hn : EvenBox n)
    {β u : ℝ} (hb : 0 ≤ β) (hu : 0 ≤ u) (m : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ pairedIntegral P P β u m = (t : ℂ) :=
  integrated P hp.inside hp.bounded hn hb hu m (gauge_reading P P hp.invariant hp.invariant u m)

variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable [NormedAlgebra ℝ A] [IsScalarTower ℝ ℂ A] [NormOneClass A] [CompleteSpace A]

def plane (P : Poly n a J) (Q : Poly n a K) (F : Fermions (Slot n) A) (β u m : ℝ) : ℂ :=
  ∫ U, (gaugeDensity β U : ℂ) *
    F.vacuum ((rear P F U * front Q F U) * heat F (wilsonH U) u m) ∂linkMeasure n

theorem plane_eq (P : Poly n a J) (Q : Poly n a K)
    {F : Fermions (Slot n) A} (hf : Filled F occupation) (β u m : ℝ) :
    plane P Q F β u m = pairedIntegral P Q β u m := by
  unfold plane pairedIntegral integrand
  apply integral_congr_ae
  filter_upwards with U
  rw [original_density,matrixValue,change_basis P Q _ F (bit_filled occupation) hf,
    pairedValue,mixed_A]

theorem plane_positive {P : Poly n a J} (hp : Admitted P) (hn : EvenBox n)
    {F : Fermions (Slot n) A} (hf : Filled F occupation)
    {β u : ℝ} (hb : 0 ≤ β) (hu : 0 ≤ u) (m : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ plane P P F β u m = (t : ℂ) := by
  rw [plane_eq P P hf]
  exact nonnegative hp hn hb hu m

#print axioms PairedWords.Admitted
#print axioms PairedWords.nonnegative
#print axioms PairedWords.plane
#print axioms PairedWords.plane_eq
#print axioms PairedWords.plane_positive

end PairedWords
end
