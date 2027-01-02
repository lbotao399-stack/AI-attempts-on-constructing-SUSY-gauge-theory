import Su2Quartic.Divided

/-! Direct two-endpoint sign comparison on the original closed supports, including distinct connected components. -/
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

variable [NeZero n] {A B : Op n}

theorem diagonal_radical (f : Slot n → ℝ) (ha : ‖A‖ ≤ 1023/1024)
    (hx : ‖Weighted.weight f f A‖ ≤ 1023/1024) :
    ‖Weighted.weight f f (radical A)‖ ≤ 1024 := by
  rw [Network.radical,Weighted.series _ _ (binomial_sum _ ha).1]
  simp only [map_smul,Weighted.power]
  exact (binomial_sum _ hx).2

omit [NeZero n] in
theorem mixed_slack (f g : Slot n → ℝ) (hA : ‖Weighted.weight f f A‖ ≤ 9)
    (hB : ‖Weighted.weight g g B‖ ≤ 9) :
    ‖Weighted.weight f g (slack A - slack B)‖ ≤
      (18/256) * ‖Weighted.weight f g (A-B)‖ := by
  rw [slack,slack,sub_sub_sub_cancel_left,← smul_sub,← neg_sub (A^2) (B^2),
    map_smul,map_neg,norm_smul,norm_neg,show ‖(1/256:ℂ)‖ = 1/256 by norm_num,pow_two,pow_two]
  have hl := (change_product_norm f f g g A B A B).trans
    (add_le_add (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hB (norm_nonneg _)))
  linarith

theorem mixed_polarity (f g : Slot n → ℝ) (ha : ‖slack A‖ ≤ 1023/1024)
    (hb : ‖slack B‖ ≤ 1023/1024)
    (hx : ‖Weighted.weight f f A‖ ≤ 9 ∧ ‖Weighted.weight f f (slack A)‖ ≤ 1023/1024)
    (hy : ‖Weighted.weight g g B‖ ≤ 9 ∧ ‖Weighted.weight g g (slack B)‖ ≤ 1023/1024) :
    ‖Weighted.weight f g (polarity A - polarity B)‖ ≤ 41536 * ‖Weighted.weight f g (A-B)‖ := by
  have hr := (mixed_radical f g ha hb hx.2 hy.2).trans
    (mul_le_mul_of_nonneg_left (mixed_slack f g hx.1 hy.1) (by norm_num))
  have hk := diagonal_radical g hb hy.2
  change ‖Weighted.weight f g (((1/16:ℂ) • A) * radical (slack A) -
      ((1/16:ℂ) • B) * radical (slack B))‖ ≤ _
  rw [smul_mul_assoc,smul_mul_assoc,← smul_sub,map_smul,norm_smul,
    show ‖(1/16:ℂ)‖ = 1/16 by norm_num]
  have hl := (change_product_norm f f g g A B (radical (slack A)) (radical (slack B))).trans
    (add_le_add (mul_le_mul hx.1 hr (norm_nonneg _) (by norm_num))
      (mul_le_mul_of_nonneg_left hk (norm_nonneg _)))
  linarith

end XuGap.Su2Construction.Quartic
end
