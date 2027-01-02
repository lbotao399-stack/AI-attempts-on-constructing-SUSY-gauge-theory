import Su2Quartic.Transport

/-! The full binomial sign series with two endpoint weights. No path of admissible interpolating fields is needed. -/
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

/-- Telescoping with separate left and right weights. Only the changed factor
carries both endpoint weights. -/
theorem change_product_norm {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq J] [DecidableEq K]
    (f : I → ℝ) (p q : J → ℝ) (g : K → ℝ)
    (A B : Matrix I J ℂ) (X Y : Matrix J K ℂ) :
    ‖Weighted.weight f g (A * X - B * Y)‖ ≤
      ‖Weighted.weight f p A‖ * ‖Weighted.weight p g (X - Y)‖ +
      ‖Weighted.weight f q (A - B)‖ * ‖Weighted.weight q g Y‖ := by
  have he : A * X - B * Y = A * (X - Y) + (A - B) * Y := by
    rw [Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [he,map_add,Weighted.compose f p,Weighted.compose f q]
  exact (norm_add_le _ _).trans (add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _))

variable [NeZero n] {A B : Op n}

theorem mixed_powers (f g : Slot n → ℝ) (ha : ‖A‖ ≤ 1023/1024) (hb : ‖B‖ ≤ 1023/1024)
    (hx : ‖Weighted.weight f f A‖ ≤ 1023/1024)
    (hy : ‖Weighted.weight g g B‖ ≤ 1023/1024) :
    Summable (fun k : ℕ => ‖Weighted.weight f g (A^k - B^k)‖) ∧
    (∑' k : ℕ, ‖Weighted.weight f g (A^k - B^k)‖) ≤ 1048576 * ‖Weighted.weight f g (A-B)‖ := by
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1023/1024)
    (by norm_num : (1023/1024:ℝ)<1)
  have hp : Summable (fun k : ℕ => Weighted.weight f g (A^k-B^k)) :=
    (Weighted.weight f g).toContinuousLinearMap.summable
      ((Summable.of_norm_bounded _ hg (geom A ha)).sub (Summable.of_norm_bounded _ hg (geom B hb)))
  refine ⟨hp.norm,recurrence hp.norm (by simp) ?_⟩
  intro k
  rw [pow_succ',pow_succ',add_comm (‖Weighted.weight f g (A - B)‖ * _)]
  apply (change_product_norm f f g g A B (A^k) (B^k)).trans
  rw [Weighted.power]
  exact add_le_add (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (geom _ hy k) (norm_nonneg _))

theorem mixed_radical (f g : Slot n → ℝ) (ha : ‖A‖ ≤ 1023/1024) (hb : ‖B‖ ≤ 1023/1024)
    (hx : ‖Weighted.weight f f A‖ ≤ 1023/1024)
    (hy : ‖Weighted.weight g g B‖ ≤ 1023/1024) :
    ‖Weighted.weight f g (radical A - radical B)‖ ≤ 1048576 * ‖Weighted.weight f g (A-B)‖ := by
  obtain ⟨hs,hbnd⟩ := mixed_powers f g ha hb hx hy
  have hh := ((binomial_sum A ha).1.hasSum.sub (binomial_sum B hb).1.hasSum).mapL
    (Weighted.weight f g).toContinuousLinearMap
  apply le_trans _ hbnd
  apply hh.norm_le_of_bounded hs.hasSum
  intro k
  change ‖Weighted.weight f g ((signCoeff k : ℂ) • A^k - (signCoeff k : ℂ) • B^k)‖ ≤ _
  rw [← smul_sub,map_smul]
  exact coeff_bound _ _

end XuGap.Su2Construction.Quartic
end
