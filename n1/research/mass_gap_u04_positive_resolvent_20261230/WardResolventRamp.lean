import XuGap.WardResolventScalar

/-!
# The exact mass interpolation in squared heights

A physical mass shift adds v(1-a) to the squared level a. In
particular a unit mode contributes no mass response.
-/

noncomputable section
namespace XuGap.WardResolvent

def mix (t : ℝ) := t^2 / (1+t^2)
def rising (v a : ℝ) := v * (1-a)
def top (t : ℝ) := Real.sqrt (mix t)
def bottom (n : ℕ) (t : ℝ) := shrink n * Real.sqrt (mix t / 2)
def toll (n : ℕ) (t : ℝ) := shrink n ^ (2*(n+1)) * mix t ^ (n+1)

theorem mix_pos {t : ℝ} (ht : 0 < t) : 0 < mix t := by unfold mix; positivity

theorem mix_lt (t : ℝ) : mix t < 1 := by
  rw [mix,div_lt_one (by positivity)]
  linarith

theorem bottom_pos (n : ℕ) {t : ℝ} (ht : 0 < t) : 0 < bottom n t :=
  mul_pos (shrink_pos _) (Real.sqrt_pos.mpr (half_pos (mix_pos ht)))

theorem top_sq {t : ℝ} (ht : 0 < t) : top t ^ 2 = mix t :=
  Real.sq_sqrt (mix_pos ht).le

theorem toll_nonneg (n : ℕ) (t : ℝ) : 0 ≤ toll n t := by
  unfold toll mix
  have h := shrink_pos n
  positivity

theorem shifted_level (a t : ℝ) :
    a + rising (mix t) a = (a+t^2) / (1+t^2) := by
  unfold rising mix
  field_simp
  ring

theorem shift_fraction {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    rising (mix t) a / (a + rising (mix t) a) =
      (1+t^2) * (t^2 / (a+t^2)) - t^2 := by
  rw [shifted_level]
  unfold rising mix
  field_simp
  ring

theorem retain_bottom (n : ℕ) {t : ℝ} (ht : 0 < t) :
    bottom n t ^ (2*(n+1)) = toll n t * ((1/2:ℝ)^(n+1)) := by
  rw [bottom,mul_pow, pow_mul (Real.sqrt _),Real.sq_sqrt (half_pos (mix_pos ht)).le,
    toll, mul_assoc, ← mul_pow]
  ring

#print axioms XuGap.WardResolvent.mix
#print axioms XuGap.WardResolvent.rising
#print axioms XuGap.WardResolvent.top
#print axioms XuGap.WardResolvent.bottom
#print axioms XuGap.WardResolvent.toll
#print axioms XuGap.WardResolvent.mix_pos
#print axioms XuGap.WardResolvent.mix_lt
#print axioms XuGap.WardResolvent.bottom_pos
#print axioms XuGap.WardResolvent.top_sq
#print axioms XuGap.WardResolvent.toll_nonneg
#print axioms XuGap.WardResolvent.shifted_level
#print axioms XuGap.WardResolvent.shift_fraction
#print axioms XuGap.WardResolvent.retain_bottom

end XuGap.WardResolvent
