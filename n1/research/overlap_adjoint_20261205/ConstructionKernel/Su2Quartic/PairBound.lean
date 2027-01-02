import Su2Quartic.MeanBound

/-! Uniform absolute bounds after integration of all spin and color entries with both pair spans charged. -/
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

/-- The two pair spans are controlled without a summation over the second anchor. -/
def spans (s : ℝ) (i j k r : Slot n) : ℝ :=
  Real.exp (s * distance i j) * Real.exp (s * distance k r)

omit [NeZero n] in
theorem spans_pos (s : ℝ) (i j k r : Slot n) : 0 < spans s i j k r :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

omit [NeZero n] in
theorem separate_rows (s : ℝ) (A : Op n) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, (∑ j, ‖A i j‖ * Real.exp (s * distance i j)) ≤ b) (i k : Slot n) :
    (∑ j, ∑ r, ‖A i j * A k r‖ * spans s i j k r) ≤ b^2 := by
  rw [sq]
  apply le_trans _ (mul_le_mul (h i) (h k) (Finset.sum_nonneg fun _ _ => by positivity) hb)
  rw [Finset.sum_mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by
    rw [norm_mul,spans]
    ring)

theorem product_row (e : Even n) (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M)
    (β : ℝ) (V : Config n) (i k : Slot n) :
    (∑ j, ∑ r, ‖expectation β m V (fun U =>
      responseMatrix β m U i j * responseMatrix β m U k r)‖ * spans d.rate i j k r) ≤
    reducedCost d.rate ^ 2 := by
  have hg := expect_sum (β:=β) (I:=Slot n × Slot n) e hm V _
    (fun z => (entry_bounded β hm i z.1).mul (entry_bounded β hm k z.2))
    (fun z => spans d.rate i z.1 k z.2)
    (fun z => (spans_pos _ _ _ _ _).le) (sq_nonneg (reducedCost d.rate)) (fun U => by
      rw [Fintype.sum_prod_type]
      exact separate_rows _ _ (reduced_nonneg d.rate_pos) (reduced_row hm hM hd β U) i k)
  rw [Fintype.sum_prod_type] at hg
  exact hg

theorem covariance_row (e : Even n) (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M)
    (β : ℝ) (V : Config n) (i k : Slot n) :
    (∑ j, ∑ r, ‖pairCov β m V i j k r‖ * spans d.rate i j k r) ≤
      2 * reducedCost d.rate ^ 2 := by
  rw [two_mul]
  apply le_trans _ (add_le_add (product_row e hm hM hd β V i k)
    (separate_rows _ _ (reduced_nonneg d.rate_pos) (quadratic_row e hm hM hd β V) i k))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [pairCov,← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (spans_pos _ _ _ _ _).le

end XuGap.Su2Construction.Quartic
end
