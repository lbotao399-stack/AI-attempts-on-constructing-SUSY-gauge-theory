import XuGap.WindowPrice
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A sharp or smoothly weighted line, summed over distinct heights

The grid may depend on the microscopic draw. A row length is a counting
length. Neither a lower bound independent of the regulator nor a rank
bound on an individual height enters the high estimate.
-/

noncomputable section
open scoped BigOperators
namespace XuGap.Measured.Window

variable {H R : Type*} [NormedField R]

def line (s : Finset H) (w a : H → R) : R := ∑ c ∈ s, w c * a c

theorem line_norm (s : Finset H) (w a : H → R) :
    ‖line s w a‖ ≤ ∑ c ∈ s, ‖w c‖*‖a c‖ := by
  unfold line
  simpa only [norm_mul] using (norm_sum_le s (fun c => w c*a c))

theorem unit_mask (s : Finset H) (w a : H → R) (hw : ∀ c ∈ s, ‖w c‖ ≤ 1) :
    ‖line s w a‖ ≤ ∑ c ∈ s, ‖a c‖ := by
  refine (line_norm s w a).trans (Finset.sum_le_sum ?_)
  intro c hc
  exact (mul_le_mul_of_nonneg_right (hw c hc) (norm_nonneg _)).trans_eq (one_mul _)

theorem mask_error (s : Finset H) (w a b : H → R) (hw : ∀ c ∈ s, ‖w c‖ ≤ 1) :
    ‖line s w a-line s w b‖ ≤ ∑ c ∈ s, ‖a c-b c‖ := by
  have h : line s w a - line s w b = line s w (fun c => a c - b c) := by
    simp only [line, mul_sub, Finset.sum_sub_distrib]
  rw [h]
  exact unit_mask _ _ _ hw

theorem sum_endpoint (s : Finset H) {U V : ℝ} (x y : H → ℝ)
    (hx : ∑ c ∈ s, x c ^ 2 ≤ U^2) (hy : ∑ c ∈ s, y c ^ 2 ≤ V^2)
    (hu : 0 ≤ U) (hv : 0 ≤ V) :
    ∑ c ∈ s, x c*y c ≤ U*V := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq s x y
  have h2 : (∑ c ∈ s, x c*y c)^2 ≤ (U*V)^2 := by
    rw [mul_pow]
    exact h1.trans (mul_le_mul hx hy (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  exact le_of_sq_le_sq h2 (mul_nonneg hu hv)

theorem scale_mask (s : Finset H) (w a : H → R) (d x y : H → ℝ) {Q U V : ℝ}
    (hd : ∀ c ∈ s, d c * ‖a c‖ ≤ x c*y c)
    (hw : ∀ c ∈ s, ‖w c‖ ≤ Q*d c) (hq : 0 ≤ Q)
    (hx : ∑ c ∈ s, x c ^ 2 ≤ U^2) (hy : ∑ c ∈ s, y c ^ 2 ≤ V^2)
    (hu : 0 ≤ U) (hv : 0 ≤ V) :
    ∑ c ∈ s, ‖w c‖*‖a c‖ ≤ Q*(U*V) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_endpoint s x y hx hy hu hv) hq)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun c hc =>
    (mul_le_mul_of_nonneg_right (hw c hc) (norm_nonneg _)).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (hd c hc) hq))

/-- The raw unit contact may be marked on the same height as the line.
No dilation of this unit contact is made. -/
theorem raw_line {m d B : ℝ} (z u : R)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hm : 0 ≤ m)
    (hz : d * ‖z‖ ≤ B) (hu : ‖u‖ ≤ B) (c : R) (hc : ‖c‖ ≤ 1-m) :
    d * ‖c*z + u‖ ≤ B + B := by
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hd).trans ?_
  rw [mul_add, norm_mul]
  have one : ‖c‖ ≤ 1 := hc.trans (sub_le_self _ hm)
  have hz' := mul_le_mul_of_nonneg_right one (norm_nonneg z)
  have hunit := mul_le_mul_of_nonneg_right hd' (norm_nonneg u)
  rw [one_mul] at hz' hunit
  exact add_le_add ((mul_le_mul_of_nonneg_left hz' hd).trans hz) (hunit.trans hu)

/-- High estimates pay 1/(a b) through the multiplier. The inverse
mass appears only in the unfiltered estimate. -/
theorem high_vs_mass {a b m U V : ℝ} (s : Finset H) (w z : H → R)
    (d x y : H → ℝ) (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (height : ∀ c ∈ s, m ≤ d c)
    (spectral : ∀ c ∈ s, d c * ‖z c‖ ≤ x c*y c)
    (hw : ∀ c ∈ s, (a*b)*‖w c‖ ≤ d c)
    (hx : ∑ c ∈ s, x c ^ 2 ≤ U^2) (hy : ∑ c ∈ s, y c ^ 2 ≤ V^2)
    (hu : 0 ≤ U) (hv : 0 ≤ V) :
    (∑ c ∈ s, ‖w c‖*‖z c‖) ≤ (a*b)⁻¹*(U*V) ∧
      (∑ c ∈ s, ‖z c‖) ≤ m⁻¹*(U*V) := by
  have hab := mul_pos ha hb
  constructor
  · exact scale_mask s w z d x y spectral (fun c hc =>
      (le_inv_mul_iff₀ hab).mpr (hw c hc)) (inv_nonneg.mpr hab.le) hx hy hu hv
  · have h := scale_mask s (fun _ => (1 : R)) z d x y spectral
      (Q := m⁻¹) (by intro c hc; rw [norm_one, le_inv_mul_iff₀ hm, mul_one]; exact height c hc)
      (inv_nonneg.mpr hm.le) hx hy hu hv
    simpa only [norm_one, one_mul] using h

#print axioms XuGap.Measured.Window.line
#print axioms XuGap.Measured.Window.line_norm
#print axioms XuGap.Measured.Window.unit_mask
#print axioms XuGap.Measured.Window.mask_error
#print axioms XuGap.Measured.Window.sum_endpoint
#print axioms XuGap.Measured.Window.scale_mask
#print axioms XuGap.Measured.Window.raw_line
#print axioms XuGap.Measured.Window.high_vs_mass

end XuGap.Measured.Window
