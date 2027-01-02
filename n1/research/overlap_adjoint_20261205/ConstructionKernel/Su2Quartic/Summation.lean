import Su2Quartic.Anchor

/-! The exact cost of the second anchor and the sufficient exponential decay for uniform summability. -/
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


open XuGap.Su2Construction.Network
variable [NeZero n] {β m M : ℝ} {V : Config n} {d : Window}

/-- Sum the second anchor, retaining its exact loss as a function of separation. -/
theorem anchor_sum {s : ℝ} (hs : 0 ≤ s) (β m : ℝ) (V : Config n) (i : Slot n) :
    rootedNorm s (Quartic.vertex β m V) i ≤
    3 * ∑ k, (∑ j, ∑ r, ‖pairCov β m V i j k r‖ * spans s i j k r) *
      Real.exp (2*s*distance i k) := by
  apply (three_pairings s β m V i).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [rootedNorm,Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (star_le hs i j k r) (norm_nonneg _)

theorem finite_bound (e : Even n) (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M)
    (β : ℝ) (V : Config n) (i : Slot n) :
    rootedNorm d.rate (Quartic.vertex β m V) i ≤
    6 * reducedCost d.rate ^ 2 * ∑ k, Real.exp (2*d.rate*distance i k) := by
  apply (anchor_sum d.rate_pos.le β m V i).trans
  rw [show (6:ℝ) * reducedCost d.rate ^ 2 = 3 * (2 * reducedCost d.rate ^ 2) by ring,
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right (covariance_row e hm hM hd β V i k) (Real.exp_pos _).le

theorem rooted_of_decay {s t C : ℝ} (hs : 0 ≤ s) (ht : 2*s < t) (hc : 0 ≤ C)
    (i : Slot n)
    (h : ∀ k, (∑ j, ∑ r, ‖pairCov β m V i j k r‖ * spans s i j k r) ≤
      C * Real.exp (-t * distance i k)) :
    rootedNorm s (Quartic.vertex β m V) i ≤
      3 * C * slotCost (t - 2*s) := by
  apply (anchor_sum hs β m V i).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left (distance_sum (sub_pos.mpr ht) i) hc)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  apply (mul_le_mul_of_nonneg_right (h k) (Real.exp_pos _).le).trans_eq
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

end XuGap.Su2Construction.Quartic
end
