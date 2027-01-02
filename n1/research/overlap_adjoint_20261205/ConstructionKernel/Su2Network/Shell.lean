import Su2Network.Distance
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Summing the two orientations separately gives a geometric bound independent of the four side lengths and the anchor. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

def axisCost (t : ℝ) : ℝ := 2 * (1 - Real.exp (-t))⁻¹

def siteCost (t : ℝ) : ℝ := axisCost t ^ 4

def slotCost (t : ℝ) : ℝ := 12 * siteCost t

theorem fee_pos {t : ℝ} (ht : 0 < t) : 0 < axisCost t := by
  have h : 0 < 1-Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  unfold axisCost
  positivity

variable [NeZero n] {t : ℝ}

theorem axis_sum (x : Fin n) (ht : 0 < t) :
    ∑ y : Fin n, Real.exp (-t * (spanAxis x y : ℝ)) ≤ axisCost t := by
  let f := fun j : Fin n => Real.exp (-t * (j.val : ℝ))
  have h : ∑ j, f j ≤ (1-Real.exp (-t))⁻¹ := by
    have hl := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    have hs := summable_geometric_of_lt_one (Real.exp_pos (-t)).le hl
    have hh := hs.sum_le_tsum (Finset.range n) (fun _ _ => by positivity)
    rw [tsum_geometric_of_lt_one (Real.exp_pos _).le hl,
      ← Fin.sum_univ_eq_sum_range] at hh
    simpa only [f,mul_comm (-t),Real.exp_nat_mul] using hh
  calc
    _ ≤ ∑ y : Fin n, (f (x-y) + f (y-x)) := by
      apply Finset.sum_le_sum
      intro y _
      unfold spanAxis
      rcases le_total (x-y).val (y-x).val with ha|ha
      · rw [min_eq_left ha]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      rw [min_eq_right ha]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
    _ = (∑ j, f j) + ∑ j, f j := by
      rw [Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) ((Equiv.subLeft x).sum_comp f) ((Equiv.subRight x).sum_comp f)
    _ ≤ _ := by unfold axisCost; linarith

theorem sites_sum (x : Site n) (ht : 0 < t) :
    ∑ y : Site n, Real.exp (-t * (length x y : ℝ)) ≤ siteCost t := by
  let w := fun i j : Fin n => Real.exp (-t * (spanAxis i j : ℝ))
  have h (i : Fin n) : ∑ j, w i j ≤ axisCost t := axis_sum i ht
  have p (i : Fin n) : 0 ≤ ∑ j, w i j :=
    Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
  have he : ∑ y : Site n, Real.exp (-t * (length x y : ℝ)) =
      (∑ j, w x.1 j) * (∑ j, w x.2.1 j) * (∑ j, w x.2.2.1 j) * ∑ j, w x.2.2.2 j := by
    simp only [Fintype.sum_prod_type,w,length,Nat.cast_add,mul_add,Real.exp_add,
      ← Finset.mul_sum,← Finset.sum_mul]
  rw [he,siteCost,show axisCost t ^ 4 = axisCost t * axisCost t * axisCost t * axisCost t by ring]
  have hp := fee_pos ht
  exact mul_le_mul (mul_le_mul (mul_le_mul (h _) (h _) (p _) hp.le) (h _) (p _)
    (by positivity)) (h _) (p _) (by positivity)

theorem slots_sum (x : Site n) (ht : 0 < t) :
    ∑ j : Slot n, Real.exp (-t * (length x j.1 : ℝ)) ≤ slotCost t := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum,← mul_assoc,show (4:ℝ)*3=12 by norm_num]
  have h := mul_le_mul_of_nonneg_left (sites_sum x ht) (by norm_num : (0:ℝ) ≤ 12)
  simpa only [slotCost,Fintype.sum_prod_type,Finset.mul_sum] using h

end XuGap.Su2Construction.Network
end
