import Su2Quartic.Hybrid

/-! At most two Wilson rows can change. Localize the difference using two independently tilted endpoints. -/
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

theorem left_diagonal {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J]
    [DecidableEq J] (f g : I → ℝ) (y : J → ℝ) (A : Matrix I J ℂ) (b : ℝ)
    (h : ∀ i j, A i j ≠ 0 → f i - g i ≤ b) :
    ‖Weighted.weight f y A‖ ≤ Real.exp b * ‖Weighted.weight g y A‖ := by
  let D := fun i => (Real.exp (min (f i - g i) b) : ℂ)
  have hd : ‖Matrix.diagonal D‖ ≤ Real.exp b := by
    apply ActualU1MatrixSpectralU01.diagonal_norm_le _ _ (Real.exp_pos b).le
    intro i
    rw [show D i = (Real.exp (min (f i - g i) b):ℂ) from rfl, Complex.norm_of_nonneg
      (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (min_le_right _ _)
  have he : Weighted.weight f y A = Matrix.diagonal D * Weighted.weight g y A := by
    ext i j
    rw [Matrix.diagonal_mul,Weighted.entry,Weighted.entry]
    by_cases hz : A i j = 0
    · simp [hz]
    unfold D
    rw [min_eq_left (h i j hz),← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,
      sub_add_sub_cancel]
  rw [he]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

variable [NeZero n] {f g : Site n → ℝ}

theorem one_wilson (ht : 0 ≤ t) (hu : t ≤ 1/16384) (hf : Slope t f) (hg : Slope t g)
    {e : Link n} {Z W : Links n} (he : Weighted.Except e Z W) :
    ‖Weighted.weight (slots f) (slots g) (wilson Z) -
      Weighted.weight (slots f) (slots g) (wilson W)‖ ≤
      (Real.exp (2*t) * 16) * (Real.exp (f e.1 - g e.1) * ‖Z e - W e‖) := by
  rw [← map_sub]
  apply (left_diagonal _ (slots g) _ _ (f e.1 - g e.1 + 2*t) ?_).trans
  · rw [map_sub,Real.exp_add]
    have h := (wilson_delta Z W ht (by linarith) hg).trans
      (mul_le_mul_of_nonneg_left (single_norm he) (by norm_num))
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
  intro i j hij
  have hh : i.1 ∈ ({e.1, advance e.1 e.2} : Finset (Site n)) := by
    by_contra hn
    exact hij (by rw [Matrix.sub_apply,wilson_same he i j hn,sub_self])
  simp only [Finset.mem_insert,Finset.mem_singleton] at hh
  unfold slots
  rcases hh with h|h
  · rw [h]; linarith
  rw [h]
  have h₁ := abs_le.mp (hf e.1 e.2)
  have h₂ := abs_le.mp (hg e.1 e.2)
  linarith

theorem change_wilson (ht : 0 ≤ t) (hu : t ≤ 1/16384) (hf : Slope t f) (hg : Slope t g)
    (U W : Config n) :
    ‖Weighted.weight (slots f) (slots g) (wilsonH U - wilsonH W)‖ ≤
      Real.exp (2*t) * 16 * change f g (actual U) (actual W) := by
  rw [map_sub,← wilson_actual,← wilson_actual]
  apply hybrid_bound (fun Z => Weighted.weight (slots f) (slots g) (wilson Z)) f g _
  · intro e Z W he _ _
    exact one_wilson ht hu hf hg he
  · intro e; exact (link_norm U e).le.trans (by norm_num)
  intro e; exact (link_norm W e).le.trans (by norm_num)

end XuGap.Su2Construction.Quartic
end
