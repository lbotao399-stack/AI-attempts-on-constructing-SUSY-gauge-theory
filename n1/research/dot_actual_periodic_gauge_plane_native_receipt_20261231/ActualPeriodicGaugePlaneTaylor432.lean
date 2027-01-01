import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-! Literal periodic gauge plane read used in original reset, after
subtracting its root constant and first affine read. The factor 2
weaker quadratic remainder than integral Taylor is sufficient for the
actual rooted norm. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Set

def actualPeriodicGaugePlaneRead432 (q x : ℝ) : ℝ := Real.sin (q*x)/q

theorem actualPeriodicGaugePlaneRootDifference432 (q x v : ℝ) (hq : 0 < q) :
    |actualPeriodicGaugePlaneRead432 q (x+v)-actualPeriodicGaugePlaneRead432 q x| ≤ |v| := by
  unfold actualPeriodicGaugePlaneRead432
  rw [←sub_div,abs_div,abs_of_pos hq]
  apply (div_le_iff₀ hq).mpr
  calc
    _ ≤ |q*(x+v)-q*x| := Real.abs_sin_sub_sin_le _ _
    _ = |v| * q := by rw [show q*(x+v)-q*x=q*v by ring,abs_mul,abs_of_pos hq]; ring

theorem actualPeriodicGaugePlaneAffineRemainder432 (q x v : ℝ) (hq : 0 < q) :
    |actualPeriodicGaugePlaneRead432 q (x+v)-actualPeriodicGaugePlaneRead432 q x -
        v*Real.cos (q*x)| ≤ q*v^2 := by
  let f := fun t : ℝ => actualPeriodicGaugePlaneRead432 q (x+t*v)-
      actualPeriodicGaugePlaneRead432 q x-t*v*Real.cos (q*x)
  let f' := fun t : ℝ => v*(Real.cos (q*(x+t*v))-Real.cos (q*x))
  have hD : ∀ t : ℝ, HasDerivAt f (f' t) t := by
    intro t
    have ha : HasDerivAt (fun t : ℝ => q*(x+t*v)) (q*v) t := by
      simpa using ((hasDerivAt_const t x).add ((hasDerivAt_id t).mul_const v)).const_mul q
    have hb := (Real.hasDerivAt_sin (q*(x+t*v))).comp t ha
    have hc : HasDerivAt (fun t : ℝ => t*v*Real.cos (q*x)) (v*Real.cos (q*x)) t := by
      simpa using (((hasDerivAt_id t).mul_const v).mul_const (Real.cos (q*x)))
    have hh := (((hb.div_const q).sub_const (actualPeriodicGaugePlaneRead432 q x)).sub hc)
    have hval : Real.cos (q * (x + t * v)) * (q * v) / q -
        v * Real.cos (q*x) = f' t := by
      dsimp [f']
      field_simp [hq.ne'] <;> ring
    rw [hval] at hh
    convert hh using 1 <;> first | rfl | (funext u; rfl) | (simp [f, actualPeriodicGaugePlaneRead432, Function.comp_apply, Pi.sub_apply])
  have hb : ∀ t ∈ Ico (0:ℝ) 1, ‖f' t‖ ≤ q*v^2 := by
    intro t ht
    rw [Real.norm_eq_abs]
    dsimp [f']
    rw [abs_mul]
    calc
      _ ≤ |v| * |q*(x+t*v)-q*x| := mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) (abs_nonneg _)
      _ = q * |t| * v^2 := by rw [show q*(x+t*v)-q*x=q*t*v by ring,abs_mul,abs_mul,abs_of_pos hq,←sq_abs]; ring
      _ ≤ q*v^2 := by
        rw [abs_of_nonneg ht.1]
        nlinarith [mul_nonneg (mul_nonneg hq.le (sub_nonneg.mpr ht.2.le)) (sq_nonneg v)]
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hD t).hasDerivWithinAt) hb
  simpa [f,Real.norm_eq_abs] using h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPeriodicGaugePlaneRootDifference432
#print axioms Step17Source.Occupied.Marked.actualPeriodicGaugePlaneAffineRemainder432
