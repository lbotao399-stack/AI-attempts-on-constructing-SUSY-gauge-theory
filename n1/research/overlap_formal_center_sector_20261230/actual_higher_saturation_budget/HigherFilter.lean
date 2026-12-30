import HigherHeat
import HigherSpectral

/-! A decreasing, nonnegative subtraction in the actual adjacent coefficient.
No support parity or lower bound on a partition function is used. -/
set_option autoImplicit false
set_option maxRecDepth 7000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655 Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open MeasureTheory Finset
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Polynomial
attribute [local instance] opCStarAlgebra
namespace Higher1655

variable {N : Side}
def powerCost (e : Order N) (U : Bkg N) (h L : ℕ) : ℝ :=
  ∑ k ∈ range L, (heat e U k - 2 * h) / 4

def residual (e : Order N) (U : Bkg N) (h L : ℕ) : ℝ :=
  (Spectral.coeffAt e (h+2) U).re - (Spectral.coeffAt e h U).re * powerCost e U h L

theorem power_cont (β : ℝ) (b : Gauge1655.Faces N) (sym : SymmetricFaces b)
    (e : Order N) (h L : ℕ) :
    Continuous (fun U : Gauge1655.supportSet β b => powerCost e U.val h L) :=
  continuous_finsetSum _ fun k _ =>
    ((heat_cont β b sym e k).sub continuous_const).div_const 4

theorem residual_zero (e : Order N) (U : Bkg N) (h : ℕ) :
    residual e U h 0 = (Spectral.coeffAt e (h+2) U).re := by
  simp [residual,powerCost]

theorem residual_step (e : Order N) (U : Bkg N) (h L : ℕ) :
    residual e U h (L+1) = residual e U h L -
      (Spectral.coeffAt e h U).re * ((heat e U L - 2 * h)/4) := by
  rw [residual, residual, powerCost, powerCost, sum_range_succ, mul_add, ← sub_sub]

section
variable (e : Order N) (U : Bkg N) (cap : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) (z : Modes N) (hz : resolves e U z)
include cap even hz

theorem power_each (k : ℕ) :
    (heat e U k - 2 * (zeroPairs U : ℝ))/4 =
      ∑ a ∈ upper z, slots z a * (1 - q a)^(k+1) := by
  rw [heat_group e U cap n even z hz k,add_sub_cancel_left]
  ring

theorem residual_lead (L : ℕ) :
    residual e U (zeroPairs U) L = (Spectral.coeffAt e (zeroPairs U) U).re *
      ∑ a ∈ upper z, slots z a * ((1 - q a)^(L+1) / q a) := by
  induction L with
  | zero =>
    rw [residual_zero,next_exact e U cap n even z hz]
    simp only [slots,Spectral.count e U z hz,zero_add,pow_one]
  | succ L ih =>
    rw [residual_step, ih, power_each e U cap n even z hz, ← mul_sub, ← sum_sub_distrib]
    refine congrArg (_ * ·) (sum_congr rfl fun a ha => ?_)
    have h := (upper_q z (circle e U cap z hz) ha).1.ne'
    rw [pow_succ _ (L+1)]
    field_simp

omit hz in
theorem off_lead (h : ℕ) (small : h ≤ 1) (off : zeroPairs U ≠ h) :
    Spectral.coeffAt e h U = 0 := by
  by_cases lt : h < zeroPairs U
  · exact coeff_below e U cap n even h lt
  · exact coeff_parity e U cap n even h (by omega)

omit hz in
theorem residual_nonneg (h L : ℕ) (small : h ≤ 1) :
    0 ≤ residual e U h L := by
  by_cases lead : zeroPairs U = h
  · subst h
    obtain ⟨w,hw⟩ := resolve e U cap
    rw [residual_lead e U cap n even w hw L]
    refine mul_nonneg (coeff_leading e U cap n even).le (sum_nonneg ?_)
    intro a ha
    obtain ⟨p,t⟩ := upper_q w (circle e U cap w hw) ha
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (pow_nonneg (sub_nonneg.mpr t.le) _ ) p.le)
  · rw [residual,off_lead e U cap n even h small lead,Complex.zero_re,zero_mul,sub_zero]
    exact (coeff_nonnegative e U cap n even (h+2)).2

omit hz in
theorem residual_decreasing (h L : ℕ) (small : h ≤ 1) :
    residual e U h (L+1) ≤ residual e U h L := by
  rw [residual_step]
  apply sub_le_self
  by_cases lead : zeroPairs U = h
  · subst h
    obtain ⟨w,hw⟩ := resolve e U cap
    rw [power_each e U cap n even w hw]
    refine mul_nonneg (coeff_leading e U cap n even).le (sum_nonneg ?_)
    intro a ha
    exact mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (sub_nonneg.mpr (upper_q w (circle e U cap w hw) ha).2.le) _)
  · rw [off_lead e U cap n even h small lead,Complex.zero_re,zero_mul]

end

end Higher1655
