import Su2Quartic.Projection

/-! All six coincidence patterns vanish in the actual unnormalized and connected readings. -/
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

omit [NeZero n] in
theorem alternating {A : Op n} (h : Aᵀ = -A) (i j k r : Slot n)
    (he : i = j ∨ i = k ∨ i = r ∨ j = k ∨ j = r ∨ k = r) :
    pairing4 A i j k r = 0 := by
  have hs (x y : Slot n) : A x y = -A y x := congrArg (fun D => D y x) h
  have hd (x : Slot n) : A x x = 0 := by linear_combination (hs x x) / 2
  unfold pairing4
  rcases he with h|h|h|h|h|h
  · subst j; rw [hd]; ring
  · subst k; rw [hd,hs j i]; ring
  · subst r; rw [hd,hs k i,hs j i]; ring
  · subst k; rw [hd]; ring
  · subst r; rw [hd,hs k j]; ring
  · subst r; rw [hd]; ring

theorem repeated (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n)
    (i j k r : Slot n) (he : i = j ∨ i = k ∨ i = r ∨ j = k ∨ j = r ∨ k = r) :
    reading n [i,j,k,r] (polynomial e hm β V) = 0 ∧
    reading n [i,j,k,r] (normalized e hm β V) = 0 ∧
    reading n [i,j,k,r] (connected e hm β V) = 0 ∧ vertex β m V i j k r = 0 := by
  have ha (U : Config (n*3)) := alternating (response_skew β m U) i j k r he
  have hb (U : Config (n*3)) := alternating (centered_skew β m V U) i j k r he
  have hc := alternating (quadratic_skew β m V) i j k r he
  have hn : reading n [i,j,k,r] (normalized e hm β V) = 0 := by
    rw [raw_four]
    simp [expectation,integrateFiber,ha]
  refine ⟨?_,hn,?_,?_⟩
  · rw [unnormalized_four]
    simp [integrateFiber,ha]
  · rw [centered_four]
    simp [expectation,integrateFiber,hb]
  rw [raw_split,hc,zero_add] at hn
  exact hn

end XuGap.Su2Construction.Quartic
end
