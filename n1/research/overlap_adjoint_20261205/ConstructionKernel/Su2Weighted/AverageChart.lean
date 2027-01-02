import Su2Weighted.TreeChart

/-! Weighted forward and transposed averages on a simultaneous complex link neighborhood. -/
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

theorem frame_at (Z : Links (n*3)) (i j : Slot (n*3)) :
    transportMatrix Z i j = if j.1 = i.1 ∧ i.2.1 = j.2.1 then
      branch Z i.1 i.2.2 j.2.2 else 0 := by
  simp [transportMatrix,blockShift,fiberColor,Matrix.kronecker,Matrix.kroneckerMap,
    Matrix.one_apply,ite_and,ite_mul]

theorem avg_at (Z : Links (n*3)) (i : Slot n) (j : Slot (n*3)) :
    avg Z i j = if i.1 = ((cells n).symm j.1).1 ∧ i.2.1 = j.2.1 then
      (1/9:ℂ) * branch Z j.1 i.2.2 j.2.2 else 0 := by
  rw [avg,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_eq_single j.1]
  · rw [Fintype.sum_prod_type,Fintype.sum_eq_single j.2.1]
    · rw [Fintype.sum_eq_single i.2.2]
      · simp only [frame_at,collapse,home,Prod.ext_iff,ite_true,and_self,and_true,ite_mul,zero_mul]
      intro b hb
      simp [collapse,home,Prod.ext_iff,hb.symm]
    intro s hs
    simp [frame_at,hs]
  intro y hy
  simp [frame_at,hy.symm]

variable [NeZero n] {t : ℝ} {f : Site (n*3) → ℝ} {Z W : Links (n*3)}

theorem back_delta (hz : ∀ e, ‖Z e‖ ≤ 2) (hw : ∀ e, ‖W e‖ ≤ 2)
    (ht : 0 ≤ t) (hp : t ≤ 1/16384) (hf : Slope t f) :
    ‖weight (slots f) (slots (coarse f)) (avg Z)ᵀ -
      weight (slots f) (slots (coarse f)) (avg W)ᵀ‖ ≤ 4096 * ‖Z-W‖ := by
  let A := (avg Z)ᵀ - (avg W)ᵀ
  have he := one_row (slots f) (slots (coarse f)) A home (by
    intro i j hij
    by_cases hj : j.1 = ((cells n).symm i.1).1
    · exact congrArg (coarse f) hj
    exact (hij (by simp [A,avg_at,hj])).elim)
    (t:=8*t) (by positivity) (by linarith) (by
      intro i
      rw [abs_sub_comm]
      change |coarse f ((cells n).symm i.1).1 - f i.1| ≤ _
      simpa only [Prod.mk.eta,Equiv.apply_symm_apply] using
        root_slope ht hf ((cells n).symm i.1).1 ((cells n).symm i.1).2)
  have ha : ‖A‖ ≤ 2048 * ‖Z-W‖ := by
    rw [show A = (avg Z - avg W)ᵀ from (Matrix.transpose_sub _ _).symm,transpose_norm]
    exact avg_delta Z W hz hw
  rw [← map_sub]
  change ‖weight (slots f) (slots (coarse f)) A‖ ≤ _
  linarith [add_norm (weight (slots f) (slots (coarse f)) A) A,
    mul_le_mul_of_nonneg_right (show 2*(8*t) ≤ 1 by linarith) (norm_nonneg A)]

theorem front_delta (hz : ∀ e, ‖Z e‖ ≤ 2) (hw : ∀ e, ‖W e‖ ≤ 2)
    (ht : 0 ≤ t) (hp : t ≤ 1/16384) (hf : Slope t f) :
    ‖weight (slots (coarse f)) (slots f) (avg Z) -
      weight (slots (coarse f)) (slots f) (avg W)‖ ≤ 4096 * ‖Z-W‖ := by
  have he := back_delta hz hw ht hp hf.neg
  rw [transpose,transpose,← Matrix.transpose_sub,transpose_norm,slots_neg,
    show coarse (-f) = -coarse f from rfl,slots_neg,neg_neg,neg_neg] at he
  exact he

end XuGap.Su2Construction.Weighted
end
