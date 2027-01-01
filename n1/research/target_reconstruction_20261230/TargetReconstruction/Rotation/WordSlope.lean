import TargetReconstruction.Rotation.WordChart
import TargetReconstruction.Rotation.WordRadial

/-! # The first derivative in squared transverse distance -/

namespace TargetReconstruction.Rotation.Word
open Complex MeasureTheory Filter Topology Metric Paper
noncomputable section

variable {F : Space → ℂ} {χ : Fin 4 → ℝ} {R : ℝ} {i j : Fin 4}

private lemma kernel_zero (R r : ℝ) (i j : Fin 4) (q : Space) :
    kernel R r i j 0 q = ↑(lap R r i q) := by
  simp [kernel, lap]

private lemma kernel_slope (R r : ℝ) (i j : Fin 4) (q : Space) :
    deriv (fun w => kernel R r i j w q) 0 =
      ↑((-r/2) * (-q i * lap R r i q) - (r^2/2) * (q j ^ 2 * lap R r i q) : ℝ) := by
  have e := (((((root_deriv.const_mul (r:ℂ)).sub_const (R:ℂ)).neg).mul_const (q i : ℂ)).cexp).mul
    (cos_root_zero (↑(r * q j : ℝ)))
  unfold kernel
  refine e.deriv.trans ?_
  simp only [Pi.neg_apply, sub_zero, sqrt_one, mul_one, sqrt_zero, zero_mul, cos_zero, lap, ofReal_exp]
  push_cast
  ring

def Law.mean (l : Law F χ R i) (r : ℝ) := χ i * l.m0 r

lemma Law.origin (l : Law F χ R i) (r : ℝ) (j : Fin 4) :
    l.chart r j 0 = ↑(l.mean r) := by
  simp only [Law.chart, kernel_zero, integral_complex_ofReal, Law.mean, Law.m0, ofReal_mul]

lemma Law.slope (l : Law F χ R i) (hj : j ≠ i) (hR : 0 < R) {r : ℝ}
    (hr : 32*R ≤ r) (hr' : R+1 ≤ r) :
    deriv (l.chart r j) 0 = ↑(χ i * ((-r/2) * l.m1 r - (r^2/2) * l.cross r j) : ℝ) := by
  have hz : (0:ℂ) ∈ window (width R r) := by
    rw [mem_window, norm_zero, zero_re]
    constructor <;> linarith [width_ge hR hr]
  rw [(l.chart_deriv hj hR hr hz).deriv]
  simp only [kernel_slope, integral_complex_ofReal, ofReal_mul]
  congr 2
  rw [integral_sub ((l.int1 hr').const_mul _) ((l.int2 hr' j).const_mul _),
    integral_const_mul, integral_const_mul]
  rfl

lemma Law.lower (l : Law F χ R i) (k : Law F χ R j) (hj : j ≠ i)
    (h : ConeFunction F χ R) {r : ℝ} (hr : 32*R ≤ r) (hr' : R+1 ≤ r)
    {B : ℝ} (hi : l.m.real Set.univ ≤ B) (hk : k.m.real Set.univ ≤ B) :
    -(B/width R r/width R r) ≤
      χ i * (k.mean r - l.mean r) + (r/2) * l.m1 r + (r^2/2) * l.cross r j := by
  have e := chart_error l k hj h hr hi hk
  rw [k.origin, l.origin, l.slope hj h.pos hr hr', ← ofReal_sub, ← ofReal_sub,
    norm_real, Real.norm_eq_abs] at e
  rcases h.sign i with a|a <;> rw [a] at e ⊢ <;> linarith [(abs_le.mp e).1, (abs_le.mp e).2]
