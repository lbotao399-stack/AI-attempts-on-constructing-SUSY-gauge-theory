import TargetReconstruction.Rotation.WordDisc
import TargetReconstruction.Rotation.WordKernel
import TargetReconstruction.Rotation.WordIntegral
import TargetReconstruction.Rotation.WordLaw

/-! # Two bounded charts on a coordinate circle -/

namespace TargetReconstruction.Rotation.Word
open Complex MeasureTheory Filter Topology Metric Paper
noncomputable section

variable {F : Space → ℂ} {χ : Fin 4 → ℝ} {R : ℝ} {i j : Fin 4}

def Law.chart (l : Law F χ R i) (r : ℝ) (j : Fin 4) (z : ℂ) :=
  (χ i : ℂ) * ∫ q, kernel R r i j z q ∂l.m

lemma Law.chart_deriv (l : Law F χ R i) (hj : j ≠ i)
    (hR : 0 < R) {r : ℝ} (hr : 32*R ≤ r) {z : ℂ} (hz : z ∈ window (width R r)) :
    HasDerivAt (l.chart r j) ((χ i : ℂ) * ∫ q, deriv (fun w => kernel R r i j w q) z ∂l.m) z := by
  apply HasDerivAt.const_mul
  apply integral_diff (window_open _) hz
  · intro w
    unfold kernel
    fun_prop
  · filter_upwards [l.cone] with q hq
    exact ⟨fun w hw => (kernel_diff _ _ _ _ _ (mem_window.mp hw).2).differentiableWithinAt,
      fun w hw => kernel_bound hR hr (mem_window.mp hw).1 (mem_window.mp hw).2 hq hj⟩

lemma Law.chart_bound (l : Law F χ R i) (hj : j ≠ i)
    (h : ConeFunction F χ R) {r : ℝ} (hr : 32*R ≤ r) {z : ℂ} (hz : z ∈ window (width R r)) :
    ‖l.chart r j z‖ ≤ l.m.real Set.univ := by
  rw [Law.chart, norm_mul, sign_norm h, one_mul, ← one_mul (l.m.real _)]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [l.cone] with q hq using
    kernel_bound h.pos hr (mem_window.mp hz).1 (mem_window.mp hz).2 hq hj

lemma sign_sq (h : ConeFunction F χ R) (i : Fin 4) : χ i * χ i = 1 := by
  rcases h.sign i with e|e <;> simp [e]

private lemma chart_real (l : Law F χ R i) (hj : j ≠ i)
    (h : ConeFunction F χ R) {r : ℝ} (hr : 32*R ≤ r) {x : ℝ}
    (hx : 0 ≤ x) (he : x < 3/4) :
    l.chart r j x = sumPair F ((r * Real.sqrt (1-x)) • axis i) ((r * Real.sqrt x) • axis j) := by
  have hs : 1/2 ≤ Real.sqrt (1-x) := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1-x),
      Real.sqrt_nonneg (1-x)]
  have hp : R ≤ r * Real.sqrt (1-x) := by
    nlinarith [h.pos, mul_le_mul_of_nonneg_left hs (by linarith [h.pos] : 0 ≤ r)]
  unfold Law.chart
  have e : kernel R r i j x = wave R (r * Real.sqrt (1-x)) (r * Real.sqrt x) i j := by
    funext q
    unfold kernel wave lap
    rw [← ofReal_one, ← ofReal_sub, root_real hx, root_real (by linarith : 0 ≤ 1-x),
      ofReal_exp]
    push_cast
    congr 2 <;> ring
  rw [e, ← l.value j hj _ _ hp, ← mul_assoc, ← ofReal_mul, sign_sq h, ofReal_one, one_mul]

lemma chart_error (l : Law F χ R i) (k : Law F χ R j) (hj : j ≠ i)
    (h : ConeFunction F χ R) {r : ℝ} (hr : 32*R ≤ r)
    {B : ℝ} (hi : l.m.real Set.univ ≤ B) (hk : k.m.real Set.univ ≤ B) :
    ‖k.chart r i 0 - l.chart r j 0 - deriv (l.chart r j) 0‖ ≤ B/width R r/width R r := by
  apply glue (width_ge h.pos hr)
    (fun z hz => (l.chart_deriv hj h.pos hr hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (k.chart_deriv hj.symm h.pos hr hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (l.chart_bound hj h hr hz).trans hi)
    (fun z hz => (k.chart_bound hj.symm h hr hz).trans hk)
  intro x hx hy
  have a := (mem_window.mp hx).2
  have b := (mem_window.mp hy).2
  simp only [sub_re, one_re, ofReal_re] at a b
  rw [chart_real l hj h hr (by linarith) a,
    ← ofReal_one, ← ofReal_sub, chart_real k hj.symm h hr (by linarith) b, sub_sub_cancel, swap]
