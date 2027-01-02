import Su2Quartic.SchurDifference

/-! Two-ended estimate at all physical points with no convexity or component assumption. -/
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
open XuGap.Su2Construction.Weighted
variable {β m M t : ℝ} {d : Window}

variable [NeZero n] {U W : Config (n*3)}

def linkDistance (i : Slot n) (e : Link (n*3)) : ℝ :=
  Network.length (Network.root i) e.1

theorem entry_difference (hU : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hW : W ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M) (i j : Slot n) :
    ‖reduced (majoranaMatrix U m) (mean U) i j - reduced (majoranaMatrix W m) (mean W) i j‖ ≤
    schurCost (2*d.rate) m * ∑ e : Link (n*3),
      Real.exp (-(2*d.rate) * (linkDistance i e + linkDistance j e)) *
        ‖actual U e - actual W e‖ := by
  let f (i : Slot n) := fun x => -(2*d.rate) * (Network.length (Network.root i) x:ℝ)
  have hs (x : Slot n) : Slope (2*d.rate) (f x) :=
    incline _ (by linarith [d.rate_pos])
  have he (x : Slot n) : slots (coarse (f x)) x = 0 := by
    change -(2*d.rate) * (Network.length (Network.root x) (Network.root x):ℝ) = 0
    simp
  have hh := (entry_bound _ i j).trans (reduced_change hU hW hm hM hd (hs i) (hs j).neg)
  rw [Weighted.entry,he,show slots (coarse (-f j)) j = 0 from neg_eq_zero.mpr (he j),
    sub_zero,Real.exp_zero,Complex.ofReal_one,one_mul,Matrix.sub_apply] at hh
  apply hh.trans_eq
  unfold change
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  simp only [f,Pi.neg_apply,linkDistance,sub_neg_eq_add,mul_add]

theorem response_difference (hU : gaugeDensity β U ≠ 0) (hW : gaugeDensity β W ≠ 0)
    (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M) (i j : Slot n) :
    ‖responseMatrix β m U i j - responseMatrix β m W i j‖ ≤
    schurCost (2*d.rate) m * Real.exp (-d.rate * distance i j) *
      ∑ e : Link (n*3), Real.exp (-d.rate * linkDistance i e) * ‖actual U e - actual W e‖ := by
  rw [responseMatrix,if_pos hU,responseMatrix,if_pos hW,mul_assoc (schurCost _ _)]
  apply (entry_difference (active hU) (active hW) hm hM hd i j).trans
  apply mul_le_mul_of_nonneg_left _ (schurCost_nonneg _ _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  rw [← mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have ht : distance i j ≤ linkDistance i e + linkDistance j e := by
    unfold distance linkDistance
    rw [Network.flip (Network.root j)]
    exact_mod_cast Network.triangle _ _ _
  have hj : 0 ≤ linkDistance j e := Nat.cast_nonneg _
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left ht d.rate_pos.le,mul_nonneg d.rate_pos.le hj]

end XuGap.Su2Construction.Quartic
end
