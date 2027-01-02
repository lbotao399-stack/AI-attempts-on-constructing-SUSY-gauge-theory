import Su2Quartic.Endpoints
import Su2Block.Seam

/-! Exact chord and distance costs for eliminating the final link of each triple. The two unsolved pieces are disjoint across the array. -/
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

theorem color_unit (u : SU2) : ‖adMatrix u‖ = 1 :=
  ActualU1MatrixSpectralU01.unitary_norm _ (adjoint_unitaryL _)

theorem solved_color (V : Config n) (w w' : Block.Fiber n) (e : Link n) :
    ‖actual (rebuild V w) (solved e) - actual (rebuild V w') (solved e)‖ ≤
      ‖adMatrix (w (Block.first e)) - adMatrix (w' (Block.first e))‖ +
      ‖adMatrix (w (Block.second e)) - adMatrix (w' (Block.second e))‖ := by
  unfold Weighted.actual solved
  rw [rebuild_solved,rebuild_solved,adjoint_mul,adjoint_mul,adjoint_inverse,
    adjoint_inverse,← Matrix.sub_mul,Matrix.star_eq_conjTranspose,
    Matrix.star_eq_conjTranspose,← Matrix.conjTranspose_sub]
  apply (norm_mul_le _ _).trans
  rw [color_unit,mul_one,Matrix.l2_opNorm_conjTranspose,adjoint_mul,adjoint_mul]
  apply (product_change _ _ _ _).trans_eq
  rw [color_unit,color_unit,mul_one,one_mul]

theorem free_sum (p : Free n → ℝ) (hp : ∀ e, 0 ≤ p e) :
    (∑ e, (p (Block.first e) + p (Block.second e))) ≤ ∑ e, p e := by
  classical
  let F : Link n ⊕ Link n → Free n := Sum.elim Block.first Block.second
  have hf : Function.Injective F := by
    intro x y h
    have he := congrArg Subtype.val h
    cases x <;> cases y <;>
      simp [F,Block.first,Block.second,piece_injective] at he ⊢ <;> exact he
  rw [Finset.sum_add_distrib]
  have he : (∑ e : Link n ⊕ Link n, p (F e)) =
      (∑ e, p (Block.first e)) + ∑ e, p (Block.second e) := by
    rw [Fintype.sum_sum_type]
    rfl
  rw [← he,← Finset.sum_image hf.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => hp e

variable [NeZero n]

theorem piece_separation (e : Link n) (j : Fin 3) :
    Network.length (solved e).1 (piece e j).1 ≤ 2 := by
  have h₀ : Network.length (piece e 0).1 (piece e 1).1 ≤ 1 := by
    rw [← Block.internal e 0 1 rfl]
    exact Network.step _ _
  have h₁ : Network.length (piece e 1).1 (piece e 2).1 ≤ 1 := by
    rw [← Block.internal e 1 2 rfl]
    exact Network.step _ _
  rw [Network.flip,solved]
  fin_cases j
  · exact (Network.triangle _ (piece e 1).1 _).trans (Nat.add_le_add h₀ h₁)
  · exact h₁.trans (by decide)
  exact (length_self _).le.trans (by decide)

theorem piece_price (ht : 0 ≤ t) (i : Slot n) (e : Link n) (j : Fin 3) :
    Real.exp (-t * linkDistance i (solved e)) ≤ Real.exp (2*t) *
      Real.exp (-t * linkDistance i (piece e j)) := by
  have hh : linkDistance i (piece e j) ≤ linkDistance i (solved e) + 2 := by
    unfold linkDistance
    exact_mod_cast (Network.triangle _ (solved e).1 _).trans
      (Nat.add_le_add_left (piece_separation e j) _)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hh ht]

end XuGap.Su2Construction.Quartic
end
