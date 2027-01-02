import Su2Quartic.Read

/-! The three oriented pairings, valid for every ordered tuple and also for repetitions. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Quartic
open XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open XuGap.Su2Construction.Weighted XuGap.Su2Construction.Fine
open CliffordAlgebra
open XuGap.Su2Construction.Scalar
variable {n l : ℕ}


def pairing4 (A : Op n) (i j k r : Slot n) : ℂ :=
  A i j * A k r - A i k * A j r + A i r * A j k

theorem two_front (u : Test (Slot n)) (k r : Slot n) (p : Bra (Slot n)) :
    reading n [k,r] (gen u * p) =
      u k * reading n [r] p - u r * reading n [k] p := by
  rw [front,one_front,reading_cons k []]

theorem three_front (u : Test (Slot n)) (j k r : Slot n) (p : Bra (Slot n)) :
    reading n [j,k,r] (gen u * p) =
      u j * reading n [k,r] p - (u k * reading n [j,r] p - u r * reading n [j,k] p) := by
  rw [front,two_front,reading_cons j [r],reading_cons j [k]]

theorem read_four {A : Op n} (ha : Aᵀ = -A) (i j k r : Slot n) :
    reading n [i,j,k,r] (Joint.weight A) = pairing4 A i j k r := by
  rw [weight_step ha,three_front,read_two ha,read_two ha,read_two ha,pairing4,sub_sub_eq_add_sub]
  abel

end XuGap.Su2Construction.Quartic
end
