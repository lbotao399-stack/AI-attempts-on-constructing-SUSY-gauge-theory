-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Push
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson MeasureTheory

private theorem event_upper {a b p q x y : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x+y) (hpq : 0 < p+q)
    (hh : p ≤ b^2*x) (hl : a^2*y ≤ q) :
    p/(p+q) - x/(x+y) ≤ (b-a)/(b+a) := by
  have hb := lt_of_lt_of_le ha hab
  have hsum : 0 < b^2*x+a^2*y := by
    have h : a^2*(x+y) ≤ b^2*x+a^2*y := by
      have hsq : a^2 ≤ b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hab) (by linarith : 0 ≤ b+a)]
      nlinarith only [mul_le_mul_of_nonneg_right hsq hx]
    exact lt_of_lt_of_le (mul_pos (sq_pos_of_pos ha) hxy) h
  have odds : p/(p+q) ≤ b^2*x/(b^2*x+a^2*y) := by
    apply (div_le_div_iff₀ hpq hsum).2
    nlinarith only [mul_le_mul hh hl (mul_nonneg (sq_nonneg a) hy) (mul_nonneg (sq_nonneg b) hx)]
  apply (sub_le_sub_right odds _).trans
  have hden : 0 < b+a := by linarith
  rw [div_sub_div _ _ hsum.ne' hxy.ne']
  apply (div_le_div_iff₀ (mul_pos hsum hxy) hden).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg (b*x-a*y))]

/-- A common positive observation of each part of a two-part distribution. -/
theorem conditional_event_distance {a b p q x y : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x+y)
    (hpx : a^2*x ≤ p) (hxp : p ≤ b^2*x)
    (hqy : a^2*y ≤ q) (hyq : q ≤ b^2*y) :
    |p/(p+q) - x/(x+y)| ≤ (b-a)/(b+a) := by
  have hsum : 0 < p+q := by
    nlinarith only [add_le_add hpx hqy,mul_pos (sq_pos_of_pos ha) hxy]
  have upper := event_upper ha hab hx hy hxy hsum hxp hqy
  have lower := event_upper ha hab hy hx (by linarith : 0 < y+x)
    (by linarith : 0 < q+p) hyq hpx
  rw [add_comm q p,add_comm y x] at lower
  have hc : p/(p+q)+q/(p+q)=1 := by rw [← add_div, div_self hsum.ne']
  have hd : x/(x+y)+y/(x+y)=1 := by rw [← add_div, div_self hxy.ne']
  exact abs_le.mpr ⟨by linarith,upper⟩

private theorem pushed_multiplier {c f : Side} {G : Gauge} (S : StepData c f)
    (β : ℝ) (h : S.IsKernel β G) (V : Config G c) (k : ℝ)
    (p x : Config G f → ℝ) (hp : Integrable p (prior G f)) (hx : Integrable x (prior G f))
    (hl : ∀ U, k*x U ≤ p U) : k*S.push β x V ≤ S.push β p V := by
  unfold StepData.push
  rw [← integral_const_mul]
  apply integral_mono ((S.push_slice h V x hx).const_mul k) (S.push_slice h V p hp)
  intro U
  simpa only [smul_eq_mul, mul_left_comm k] using
    mul_le_mul_of_nonneg_left (hl U) (S.density_positive β U V)

private theorem pushed_upper {c f : Side} {G : Gauge} (S : StepData c f)
    (β : ℝ) (h : S.IsKernel β G) (V : Config G c) (k : ℝ)
    (p x : Config G f → ℝ) (hp : Integrable p (prior G f)) (hx : Integrable x (prior G f))
    (hu : ∀ U, p U ≤ k*x U) : S.push β p V ≤ k*S.push β x V := by
  unfold StepData.push
  rw [← integral_const_mul]
  apply integral_mono (S.push_slice h V p hp) ((S.push_slice h V x hx).const_mul k)
  intro U
  simpa only [smul_eq_mul, mul_left_comm k] using
    mul_le_mul_of_nonneg_left (hu U) (S.density_positive β U V)

/-- At each actual October output of positive reference density, the normalized
    mass of a fine event obeys the sharp two-part perturbation bound. -/
theorem october_conditional_event_distance {c f : Side} {G : Gauge} (S : StepData c f)
    (β : ℝ) (h : S.IsKernel β G) (V : Config G c) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (p q x y : Config G f → ℝ) (hp : Integrable p (prior G f)) (hq : Integrable q (prior G f))
    (hx : Integrable x (prior G f)) (hy : Integrable y (prior G f))
    (nx : ∀ U, 0 ≤ x U) (ny : ∀ U, 0 ≤ y U)
    (px : ∀ U, a^2*x U ≤ p U) (xp : ∀ U, p U ≤ b^2*x U)
    (qy : ∀ U, a^2*y U ≤ q U) (yq : ∀ U, q U ≤ b^2*y U)
    (hv : 0 < S.push β x V + S.push β y V) :
    |S.push β p V/(S.push β p V+S.push β q V) -
      S.push β x V/(S.push β x V+S.push β y V)| ≤ (b-a)/(b+a) := by
  apply conditional_event_distance ha hab _ _ hv
    (pushed_multiplier S β h V _ p x hp hx px) (pushed_upper S β h V _ p x hp hx xp)
    (pushed_multiplier S β h V _ q y hq hy qy) (pushed_upper S β h V _ q y hq hy yq)
  · exact integral_nonneg fun U => mul_nonneg (S.density_positive β U V) (nx U)
  · exact integral_nonneg fun U => mul_nonneg (S.density_positive β U V) (ny U)

#print axioms october_conditional_event_distance
end OctoberRecovery
