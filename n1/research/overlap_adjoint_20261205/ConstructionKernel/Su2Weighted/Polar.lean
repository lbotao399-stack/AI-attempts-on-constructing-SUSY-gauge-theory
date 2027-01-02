import Su2Weighted.Binomial

/-! Stability of the original binomial polarity for arbitrary complex perturbations in a fixed operator ball. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Fine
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

variable [NeZero n]

theorem product_change {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq J] [DecidableEq K]
    (A X : Matrix I J ℂ) (B Y : Matrix J K ℂ) :
    ‖A*B-X*Y‖ ≤ ‖A-X‖*‖B‖ + ‖X‖*‖B-Y‖ := by
  rw [show A*B-X*Y=(A-X)*B+X*(B-Y) by rw [Matrix.sub_mul,Matrix.mul_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _))

theorem add_norm {E : Type} [NormedAddCommGroup E] (A B : E) : ‖A‖ ≤ ‖A-B‖ + ‖B‖ :=
  by simpa only [sub_add_cancel] using norm_add_le (A-B) B

omit [NeZero n] in
theorem slack_change (P H : Op n) (hn : ‖H‖ ≤ 8) (hd : ‖P-H‖ ≤ 1/1024) :
    ‖slack P - slack H‖ ≤ ‖P-H‖/8 := by
  have hp : ‖P‖ ≤ 9 := by linarith [add_norm P H]
  rw [slack,slack,sub_sub_sub_cancel_left,norm_sub_rev,← smul_sub,norm_smul,
    show ‖(1/256:ℂ)‖ = 1/256 by norm_num,pow_two,pow_two]
  have h := (product_change P H P H).trans
    (add_le_add (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hn (norm_nonneg _)))
  linarith [norm_nonneg (P-H)]

omit [NeZero n] in
theorem perturbed_slack (P H : Op n) (hn : ‖H‖ ≤ 8) (hs : ‖slack H‖ ≤ 511/512)
    (hd : ‖P-H‖ ≤ 1/1024) : ‖slack P‖ ≤ 1023/1024 := by
  linarith [add_norm (slack P) (slack H),slack_change P H hn hd]

theorem polarity_change (P H : Op n) (hn : ‖H‖ ≤ 8) (hs : ‖slack H‖ ≤ 511/512)
    (hd : ‖P-H‖ ≤ 1/1024) :
    ‖polarity P - polarity H‖ ≤ 65600 * ‖P-H‖ := by
  have hp := perturbed_slack P H hn hs hd
  have hb := (binomial_sum (slack P) hp).2
  have hc := (binomial_change _ _ hp (show ‖slack H‖ ≤ 1023/1024 by linarith)).trans
    (mul_le_mul_of_nonneg_left (slack_change P H hn hd) (by norm_num))
  unfold polarity
  apply (product_change _ _ _ _).trans
  rw [← smul_sub,norm_smul,norm_smul,show ‖(1/16:ℂ)‖ = 1/16 by norm_num]
  refine (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left hn (by norm_num)) hc (norm_nonneg _)
      (by norm_num))).trans ?_
  linarith

theorem polarity_weight (f : Slot n → ℝ) (H : Op n) (hs : ‖slack H‖ ≤ 1023/1024) :
    weight f f (polarity H) = polarity (weight f f H) := by
  rw [polarity,polarity,compose f f,map_smul,series f _ (binomial_sum _ hs).1]
  simp only [map_smul,power,slack,map_sub,identity]

end XuGap.Su2Construction.Weighted
end
