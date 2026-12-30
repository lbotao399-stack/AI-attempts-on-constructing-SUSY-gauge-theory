import PairedWords.GlueHeat

/-! The untwisted flow with the polynomial inserted is a Hermitian kernel. -/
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

theorem diagonal_glue (P : Poly n a J) (hp : P.Inside)
    (hn : EvenBox n) {u : ℝ} (hu : 0 ≤ u) (m : ℝ) (U V : Config n) :
    matrixValue P P u m (paste a U V) =
    complexFlow (localDrift (restricted a ∅) u) (scatter edgeVector u) (enter a)
      (endRow P m) occHalf (fun _ => 1) U V := glued P P hp hp hn hu m U V

theorem swap (P : Poly n a J) (hp : P.Inside)
    (hn : EvenBox n) {u : ℝ} (hu : 0 ≤ u) (m : ℝ) (U V : Config n) :
    conj (matrixValue P P u m (paste a U V)) = matrixValue P P u m (paste a V U) := by
  rw [diagonal_glue P hp hn hu,diagonal_glue P hp hn hu,complex_swap]

theorem gram (P : Poly n a J) (hp : P.Inside)
    (hn : EvenBox n) {u : ℝ} (hu : 0 ≤ u) (m : ℝ) :
    Tested (fun U V => (matrixValue P P u m (paste a U V)).re) := by
  simp_rw [diagonal_glue P hp hn hu]
  change Tested (twisted (localDrift (restricted a ∅) u) (scatter edgeVector u) (enter a)
    (endRow P m) occHalf (fun _ => 1))
  rw [twisted_one]
  exact positive_flow _ _ _ _ _

#print axioms PairedWords.diagonal_glue
#print axioms PairedWords.swap
#print axioms PairedWords.gram

end PairedWords
end
