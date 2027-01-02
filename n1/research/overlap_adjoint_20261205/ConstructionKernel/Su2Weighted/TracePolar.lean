import Su2Weighted.TracePower

/-! A weighted trace-ideal difference for the full overlap between two possibly nonnormal Wilson matrices. -/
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

variable [NeZero n] {P H : Op n} {r : ℝ}

omit [NeZero n] in
theorem trace_slack (hp : ‖P‖ ≤ 9) (hn : ‖H‖ ≤ 9) (h : TraceBound (P-H) r) :
    TraceBound (slack P - slack H) (r/8) := by
  rw [slack,slack,sub_sub_sub_cancel_left,← smul_sub,← neg_sub (P^2),pow_two,pow_two]
  apply ((trace_product h h).neg.scale _).mono
  rw [show ‖(1/256:ℂ)‖ = 1/256 by norm_num]
  linarith [mul_le_mul_of_nonneg_left hp h.nonneg,
    mul_le_mul_of_nonneg_right hn h.nonneg,h.nonneg]

theorem trace_polarity (hp : ‖P‖ ≤ 9) (hn : ‖H‖ ≤ 9)
    (hps : ‖slack P‖ ≤ 1023/1024) (hs : ‖slack H‖ ≤ 1023/1024)
    (h : TraceBound (P-H) r) :
    TraceBound (polarity P - polarity H) (80000*r) := by
  have hb := trace_binomial hps hs (trace_slack hp hn h)
  have ha := h.scale (1/16:ℂ)
  rw [smul_sub,show ‖(1/16:ℂ)‖ = 1/16 by norm_num] at ha
  apply (trace_product ha hb).mono
  rw [norm_smul,show ‖(1/16:ℂ)‖ = 1/16 by norm_num]
  linarith [mul_le_mul_of_nonneg_left (binomial_sum (slack P) hps).2 ha.nonneg,
    mul_le_mul_of_nonneg_right hn hb.nonneg,h.nonneg]

theorem trace_dirac (hp : ‖P‖ ≤ 9) (hn : ‖H‖ ≤ 9)
    (hps : ‖slack P‖ ≤ 1023/1024) (hs : ‖slack H‖ ≤ 1023/1024)
    (h : TraceBound (P-H) r) (m : ℝ) :
    TraceBound (dirac m P - dirac m H) (|1-m| * (40000*r)) := by
  rw [dirac,dirac,add_sub_add_left_eq_sub,← smul_sub,← smul_sub,
    add_sub_add_left_eq_sub,← mul_sub]
  apply ((((trace_polarity hp hn hps hs h).left chir).scale _).scale _).mono
  rw [Complex.norm_real,Real.norm_eq_abs,show ‖(1/2:ℂ)‖=1/2 by norm_num,grading_norm]
  exact le_of_eq (by ring)

end XuGap.Su2Construction.Weighted
end
