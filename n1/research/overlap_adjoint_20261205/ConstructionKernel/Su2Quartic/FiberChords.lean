import Su2Quartic.Solved

/-! Exact pullback of the weighted two-endpoint estimate to every independent Haar coordinate, including the shared solved links. -/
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

variable [NeZero n] {V : Config n} {w w' : Block.Fiber n}

def chord (s : ℝ) (i : Slot n) (w w' : Block.Fiber n) (e : Free n) :=
  Real.exp (-s * linkDistance i e.val) * ‖adMatrix (w e) - adMatrix (w' e)‖

omit [NeZero n] in
theorem chord_nonneg (s : ℝ) (i : Slot n) (w w' : Block.Fiber n) (e : Free n) :
    0 ≤ chord s i w w' e :=
  mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

theorem solved_chord (ht : 0 ≤ t) (i : Slot n) (V : Config n) (w w' : Block.Fiber n) (e : Link n) :
    Real.exp (-t * linkDistance i (solved e)) *
      ‖actual (rebuild V w) (solved e) - actual (rebuild V w') (solved e)‖ ≤
    Real.exp (2*t) * (chord t i w w' (Block.first e) + chord t i w w' (Block.second e)) := by
  apply (mul_le_mul_of_nonneg_left (solved_color V w w' e) (Real.exp_pos _).le).trans
  rw [mul_add,mul_add,chord,chord,← mul_assoc,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (piece_price ht i e 0) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (piece_price ht i e 1) (norm_nonneg _))

theorem fiber_chord (ht : 0 ≤ t) (i : Slot n) (V : Config n) (w w' : Block.Fiber n) :
    (∑ e, Real.exp (-t * linkDistance i e) *
      ‖actual (rebuild V w) e - actual (rebuild V w') e‖) ≤
    (1 + Real.exp (2*t)) * ∑ e, chord t i w w' e := by
  rw [← (linkOrder n).sum_comp,Fintype.sum_sum_type,add_mul,one_mul]
  simp only [free_order,solved_order]
  apply add_le_add
  · apply le_of_eq
    exact Finset.sum_congr rfl fun e _ => by
      rw [Weighted.actual,Weighted.actual,rebuild_free,rebuild_free,chord]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (free_sum (chord t i w w') (chord_nonneg _ _ _ _)) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ => solved_chord ht i V w w' e

def fiberCost (s m : ℝ) := schurCost (2*s) m * (1 + Real.exp (2*s))

theorem fiber_response (h : gaugeDensity β (rebuild V w) ≠ 0)
    (h' : gaugeDensity β (rebuild V w') ≠ 0)
    (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M) (i j : Slot n) :
    ‖responseMatrix β m (rebuild V w) i j - responseMatrix β m (rebuild V w') i j‖ ≤
      fiberCost d.rate m * Real.exp (-d.rate * distance i j) * ∑ e, chord d.rate i w w' e := by
  apply (response_difference h h' hm hM hd i j).trans
  apply (mul_le_mul_of_nonneg_left (fiber_chord d.rate_pos.le i V w w')
    (mul_nonneg (schurCost_nonneg _ _) (Real.exp_pos _).le)).trans_eq
  unfold fiberCost
  ring

end XuGap.Su2Construction.Quartic
end
