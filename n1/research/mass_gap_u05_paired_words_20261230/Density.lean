import PairedWords.Gram
import TwistedVacuum.Cancellation

/-! Include the two collar boundaries by the positive face multipliers. -/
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

def sample (P : Poly n a J) (β u m : ℝ) (U V : Config n) : ℝ :=
  density β ∅ (paste a U V) * (matrixValue P P u m (paste a U V)).re

theorem sample_gram (P : Poly n a J) (hp : P.Inside)
    (hn : EvenBox n) {β u : ℝ} (hb : 0 ≤ β) (hu : 0 ≤ u) (m : ℝ) :
    Tested (sample P β u m) := by
  have g := gram P hp hn hu m
  constructor
  · intro U V
    exact congrArg₂ (· * ·) (density_swap hn hb a ∅ V U) (g.swap U V)
  · intro ι _ x
    have e (U V : Config n) : density β ∅ (paste a U V) =
        cut (across β a) (board a) (bulk β a ∅) U V := by
      simpa only [Finset.erase_empty] using factor_identity hn β a ∅ U V
    simp only [sample,e,cut]
    exact ((rankOne (fun i => bulk β a ∅ (x i))).mul
      (across_positive hb a (board a ∘ x))) _ (g.pos x)

#print axioms PairedWords.sample
#print axioms PairedWords.sample_gram

end PairedWords
end
