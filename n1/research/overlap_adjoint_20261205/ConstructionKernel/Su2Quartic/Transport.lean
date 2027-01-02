import Su2Quartic.Diagonal

/-! Both transported block maps with the actual solved links. The support bound uses eight links from the retained origin. -/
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

variable [NeZero n] {f g : Site (n*3) → ℝ}

theorem one_average (ht : 0 ≤ t) (hu : t ≤ 1/16384) (hf : Slope t f) (hg : Slope t g)
    {e : Link (n*3)} {Z W : Links (n*3)} (he : Weighted.Except e Z W)
    (hz : ∀ e, ‖Z e‖ ≤ 2) (hw : ∀ e, ‖W e‖ ≤ 2) :
    ‖Weighted.weight (slots (coarse f)) (slots g) (avg Z) -
      Weighted.weight (slots (coarse f)) (slots g) (avg W)‖ ≤
      (Real.exp (16*t) * 4096) * (Real.exp (f e.1 - g e.1) * ‖Z e - W e‖) := by
  rw [← map_sub]
  apply (left_diagonal _ (slots (coarse g)) _ _ (f e.1 - g e.1 + 16*t) ?_).trans
  · rw [map_sub,Real.exp_add]
    have h := (front_delta hz hw ht hu hg).trans
      (mul_le_mul_of_nonneg_left (single_norm he) (by norm_num))
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
  intro i j hij
  let p := (cells n).symm e.1
  have hh : i.1 = p.1 := by
    by_contra hn
    exact hij (by rw [Matrix.sub_apply,avg_same he i j hn,sub_self])
  have hp : cells n (p.1,p.2) = e.1 := (cells n).apply_symm_apply e.1
  have h₁ := root_slope ht hf p.1 p.2
  have h₂ := root_slope ht hg p.1 p.2
  rw [hp] at h₁ h₂
  unfold slots
  rw [hh]
  linarith [abs_le.mp h₁,abs_le.mp h₂]

theorem change_average (ht : 0 ≤ t) (hu : t ≤ 1/16384) (hf : Slope t f) (hg : Slope t g)
    (U W : Config (n*3)) :
    ‖Weighted.weight (slots (coarse f)) (slots g) (average U - average W)‖ ≤
      Real.exp (16*t) * 4096 * change f g (actual U) (actual W) := by
  rw [map_sub,← avg_actual,← avg_actual]
  apply hybrid_bound (fun Z => Weighted.weight (slots (coarse f)) (slots g) (avg Z)) f g _
  · intro e Z W he hz hw
    exact one_average ht hu hf hg he hz hw
  · intro e; exact (link_norm U e).le.trans (by norm_num)
  intro e; exact (link_norm W e).le.trans (by norm_num)

theorem change_back (ht : 0 ≤ t) (hu : t ≤ 1/16384) (hf : Slope t f) (hg : Slope t g)
    (U W : Config (n*3)) :
    ‖Weighted.weight (slots f) (slots (coarse g)) ((average U)ᵀ - (average W)ᵀ)‖ ≤
      Real.exp (16*t) * 4096 * change f g (actual U) (actual W) := by
  rw [← Matrix.transpose_sub,Weighted.transpose,transpose_norm]
  have hh := change_average ht hu hg.neg hf.neg U W
  rw [slots_neg,show coarse (-g) = -coarse g from rfl,slots_neg] at hh
  simpa only [change,Pi.neg_apply,neg_sub_neg] using hh

end XuGap.Su2Construction.Quartic
end
