import Su2Quartic.Cumulant

/-! Raw and centered coefficients. Vanishing of the entire exterior density over every null fiber. -/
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


open ActualU1GaugeContinuityU01 ActualU2GaugeMass
variable [NeZero n] {β m : ℝ} {V : Config n}

theorem body (e : Even n) (hm : 0 ≤ m) (hp : 0 < partition β m V) :
    reading n [] (normalized e hm β V) = 1 ∧
    reading n [] (connected e hm β V) = 1 := by
  rw [normalized_read,connected_read]
  simp only [read_empty,expect_const hp,and_self]

theorem second (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) (i j : Slot n) :
    reading n [i,j] (normalized e hm β V) = quadratic β m V i j := by
  rw [normalized_read]
  simp only [read_two (response_skew _ _ _)]
  rfl

theorem second_cancel (e : Even n) (hm : 0 ≤ m) (hp : 0 < partition β m V) (i j : Slot n) :
    reading n [i,j] (connected e hm β V) = 0 := by
  rw [connected_read]
  simp only [read_two (centered_skew _ _ _ _),Matrix.sub_apply]
  rw [expect_sub (entry_bounded β hm i j) (bounded_continuous continuous_const),expect_const hp]
  exact sub_self _

theorem raw_four (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) (i j k r : Slot n) :
    reading n [i,j,k,r] (normalized e hm β V) =
      expectation β m V (fun U => pairing4 (responseMatrix β m U) i j k r) := by
  rw [normalized_read]
  simp only [read_four (response_skew _ _ _)]

theorem centered_four (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) (i j k r : Slot n) :
    reading n [i,j,k,r] (connected e hm β V) =
      expectation β m V (fun U => pairing4 (responseMatrix β m U - quadratic β m V) i j k r) := by
  rw [connected_read]
  simp only [read_four (centered_skew _ _ _ _)]

theorem unnormalized_four (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) (i j k r : Slot n) :
    reading n [i,j,k,r] (polynomial e hm β V) =
      integrateFiber (fun U => (density β m U:ℂ) * pairing4 (responseMatrix β m U) i j k r) V := by
  rw [polynomial_read]
  simp only [read_four (response_skew _ _ _)]

theorem absent (e : Even n) (hm : 0 ≤ m) (hz : partition β m V = 0) :
    polynomial e hm β V = 0 := by
  have hz' := (partition_pos e hm β V).not.mp (not_lt_of_ge hz.le)
  push_neg at hz'
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  rw [polynomial_read,integrateFiber]
  simp [density,hz']

end XuGap.Su2Construction.Quartic
end
