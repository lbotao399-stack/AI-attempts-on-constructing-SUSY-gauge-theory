import OriginalGroupedHolder851

/-! Exact original normal GW circle scalar for the opposite-Weyl
inner spectral line, and critical same-law signed-source price.
The actual spectral decomposition/row endpoint inequality remains
the physical input; no artificial independent height law. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace Overlap.SeaMass.GroupedCharge

def gwEigen (c s : ℝ) : ℂ := ⟨c*c,c*s⟩
def gwMass (m c s : ℝ) : ℂ := (m:ℂ)+(1-(m:ℂ))*gwEigen c s
def gwHeightSq (m c : ℝ) : ℝ := c^2+m^2*(1-c^2)
def gwCentered (m c s : ℝ) : ℂ := (1-gwEigen c s)/gwMass m c s

theorem gw_mass_normSq (m c s : ℝ) (hs : c^2+s^2=1) :
    Complex.normSq (gwMass m c s) = gwHeightSq m c := by
  simp [gwMass,gwEigen,gwHeightSq,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  linear_combination c^2*(1-m)^2*hs

theorem gw_numerator_normSq (c s : ℝ) (hs : c^2+s^2=1) :
    Complex.normSq (1-gwEigen c s) = 1-c^2 := by
  simp [gwEigen,Complex.normSq_apply]
  linear_combination c^2*hs

theorem gw_height_pos (m c s : ℝ) (hm : 0 < m) (hs : c^2+s^2=1) :
    0 < gwHeightSq m c := by
  unfold gwHeightSq
  by_cases h : c=0
  · simp [h, sq_pos_of_pos hm]
  · have hc : 0 < c^2 := sq_pos_of_ne_zero h
    have hs' : 0 ≤ 1-c^2 := by nlinarith [sq_nonneg s]
    positivity

theorem gw_centered_normSq (m c s : ℝ) (hs : c^2+s^2=1) :
    Complex.normSq (gwCentered m c s) = (1-c^2)/gwHeightSq m c := by
  rw [gwCentered,Complex.normSq_div,gw_numerator_normSq c s hs,gw_mass_normSq m c s hs]

theorem gw_centered_real (m c s : ℝ) (hs : c^2+s^2=1) :
    (gwCentered m c s).re = m*(1-c^2)/gwHeightSq m c := by
  rw [gwCentered,Complex.div_re,gw_mass_normSq m c s hs]
  simp [gwMass,gwEigen,Complex.mul_re,Complex.mul_im]
  rw [← add_div]
  congr 1
  linear_combination -c^2*(1-m)*hs

theorem gw_centered_imag (m c s : ℝ) (hs : c^2+s^2=1) :
    (gwCentered m c s).im = -(c*s)/gwHeightSq m c := by
  rw [gwCentered,Complex.div_im,gw_mass_normSq m c s hs]
  simp [gwMass,gwEigen,Complex.mul_re,Complex.mul_im]
  rw [← sub_div]
  congr 1
  ring

theorem gw_centered_real_positive (m c s : ℝ) (hs : c^2+s^2=1) :
    (gwCentered m c s).re = m*Complex.normSq (gwCentered m c s) := by
  rw [gw_centered_real m c s hs,gw_centered_normSq m c s hs,mul_div_assoc]

theorem gw_opposite_ratio (m c s : ℝ) (hm : 0 < m) (hc : 0 ≤ c) (hs0 : 0 < s)
    (hs : c^2+s^2=1) :
    |(gwCentered m c s).im| = (c/s)*Complex.normSq (gwCentered m c s) := by
  rw [gw_centered_imag m c s hs,gw_centered_normSq m c s hs,abs_div,abs_neg,
    abs_of_nonneg (mul_nonneg hc hs0.le),abs_of_pos (gw_height_pos m c s hm hs)]
  field_simp [hs0.ne', (gw_height_pos m c s hm hs).ne']
  linear_combination c * hs

theorem gw_opposite_small (m c s b : ℝ) (hm : 0 < m) (hc : 0 ≤ c) (hs0 : 0 < s)
    (hs : c^2+s^2=1) (hcb : c≤b) (hb : b≤1/2) :
    |(gwCentered m c s).im| ≤ 2*b*Complex.normSq (gwCentered m c s) := by
  rw [gw_opposite_ratio m c s hm hc hs0 hs]
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  apply (div_le_iff₀ hs0).mpr
  have hs1 : 1/2 ≤ s := by
    nlinarith [sq_nonneg s]
  have hb0 : 0 ≤ b := hc.trans hcb
  nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hs1)]

theorem opposite_charge_identity (q : ℝ) :
    (|q-1|+|q+1|)/2 = max 1 |q| := by
  rcases le_total 0 q with hq | hq
  · rw [abs_of_nonneg hq,abs_of_nonneg (by linarith : 0≤q+1)]
    rcases le_total q 1 with h | h
    · rw [abs_of_nonpos (by linarith : q-1≤0),max_eq_left h]
      ring
    · rw [abs_of_nonneg (by linarith : 0≤q-1),max_eq_right h]
      ring
  · rw [abs_of_nonpos hq,abs_of_nonpos (by linarith : q-1≤0)]
    rcases le_total (-q) 1 with h | h
    · rw [abs_of_nonneg (by linarith : 0≤q+1),max_eq_left h]
      ring
    · rw [abs_of_nonpos (by linarith : q+1≤0),max_eq_right h]
      ring

theorem opposite_charge_sum (S : Finset ℤ) (t : ℝ) (ht : 1 ≤ t) :
    (∑ q ∈ S, Real.exp (t-t* (|(q:ℝ)-1|+|(q:ℝ)+1|)/2))
      ≤ Real.exp 1 * ∑' q : ℤ, Real.exp (-|(q:ℝ)|) := by
  calc
    _ = ∑ q ∈ S, Real.exp (-t*max 0 (|(q:ℝ)|-1)) := by
      apply Finset.sum_congr rfl
      intro q _
      congr 1
      rw [show t-t*(|(q:ℝ)-1|+|(q:ℝ)+1|)/2 =
        t-t*((|(q:ℝ)-1|+|(q:ℝ)+1|)/2) by ring, opposite_charge_identity]
      rcases le_total |(q:ℝ)| 1 with h | h
      · rw [max_eq_left h,max_eq_left (sub_nonpos.mpr h)]
        ring
      · rw [max_eq_right h,max_eq_right (sub_nonneg.mpr h)]
        ring
    _ ≤ _ := finite_sector_sum S 1 t ht

theorem opposite_physical_scale (m M a κ : ℝ) (hm : 0 < m) (hM : 0 < M) :
    (a*κ/m) * Real.exp (-Real.log (M/m)) = a*κ/M := by
  rw [Real.exp_neg,Real.exp_log (div_pos hM hm)]
  field_simp

#print axioms Overlap.SeaMass.GroupedCharge.gw_mass_normSq
#print axioms Overlap.SeaMass.GroupedCharge.gw_numerator_normSq
#print axioms Overlap.SeaMass.GroupedCharge.gw_centered_normSq
#print axioms Overlap.SeaMass.GroupedCharge.gw_centered_real_positive
#print axioms Overlap.SeaMass.GroupedCharge.gw_centered_imag
#print axioms Overlap.SeaMass.GroupedCharge.gw_opposite_ratio
#print axioms Overlap.SeaMass.GroupedCharge.gw_opposite_small
#print axioms Overlap.SeaMass.GroupedCharge.opposite_charge_identity
#print axioms Overlap.SeaMass.GroupedCharge.opposite_charge_sum
#print axioms Overlap.SeaMass.GroupedCharge.opposite_physical_scale

end Overlap.SeaMass.GroupedCharge
