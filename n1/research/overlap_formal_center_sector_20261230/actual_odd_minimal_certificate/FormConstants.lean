import OddCartan

/-! Scalar bounds for the two magnetic planes at side twenty. -/
set_option autoImplicit false
noncomputable section
open Real
namespace Actual1655.EvenFlux

def formTheta : ℝ := Real.pi/200
def formTan : ℝ := Real.sin (formTheta/2) / Real.cos (formTheta/2)
def formA : ℝ := 2*formTan
def formB : ℝ := 2*(formA*(1+formTan)+(1-Real.cos formTheta))

theorem form_pi : π < 16/5 := by
  have p : (141:ℝ)/100 < √2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have c : (12:ℝ)/13 < cos (π/8) := by
    rw [cos_pi_div_eight]
    nlinarith [Real.sq_sqrt (show 0 ≤ 2 + √2 by positivity), Real.sqrt_nonneg (2+√2)]
  have s : sin (π/8) < 5/13 := by nlinarith [Real.sin_sq_add_cos_sq (π/8)]
  have y := (chord_sine (π/16) (by positivity) (by linarith [Real.pi_pos])).1
  have z := mul_le_mul_of_nonneg_right y
    (show 0 ≤ 2*cos (π/16) by
      have k := Real.cos_le_cos_of_nonneg_of_le_pi
        (x:=π/16) (y:=π/8) (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      linarith)
  have st := Real.sin_two_mul (π/16)
  have ct := Real.cos_two_mul (π/16)
  rw [show 2*(π/16)=π/8 by ring] at st ct
  have m : π/16 * (1+cos (π/8)) ≤ sin (π/8) := by
    rw [ct,st]
    linarith
  by_contra! bad
  nlinarith [mul_le_mul_of_nonneg_right bad (show 0 ≤ 1+cos (π/8) by linarith)]

theorem formTheta_bounds : (15:ℝ)/1000 ≤ formTheta ∧ formTheta < 16/1000 := by
  unfold formTheta
  constructor <;> linarith [cartan_pi_range.1,form_pi]

theorem form_half_cos : (9999:ℝ)/10000 < cos (formTheta/2) := by
  obtain ⟨p,q⟩ := formTheta_bounds
  have k : formTheta/2 ≤ π/8 := by linarith [cartan_pi_range.1]
  have c := eighth_cos_bound.trans_le (Real.cos_le_cos_of_nonneg_of_le_pi
    (by linarith) (by linarith [Real.pi_pos]) k)
  obtain ⟨h,d⟩ := chord_sine (formTheta/2) (by linarith) (by linarith [cartan_pi_range.1])
  have pos : 0 ≤ sin (formTheta/2) := le_trans (mul_nonneg (by linarith) (by linarith)) h
  nlinarith [Real.sin_sq_add_cos_sq (formTheta/2)]

theorem formA_bounds : (15:ℝ)/1000 ≤ formA ∧ formA ≤ 1601/100000 := by
  obtain ⟨p,q⟩ := formTheta_bounds
  obtain ⟨lo,hi⟩ := chord_sine (formTheta/2) (by linarith) (by linarith [cartan_pi_range.1])
  have pos : 0 < cos (formTheta/2) := by linarith [form_half_cos]
  rw [formA,formTan,← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ pos).mpr
    nlinarith
  apply (div_le_iff₀ pos).mpr
  linarith [form_half_cos]

theorem formB_bound : formB ≤ (33:ℝ)/1000 := by
  obtain ⟨p,q⟩ := formTheta_bounds
  obtain ⟨lo,hi⟩ := chord_sine (formTheta/2) (by linarith) (by linarith [cartan_pi_range.1])
  have pos : 0 ≤ sin (formTheta/2) :=
    le_trans (mul_nonneg (by linarith) (by linarith [form_half_cos])) lo
  have cs := Real.cos_two_mul_eq_one_sub (formTheta/2)
  rw [show 2*(formTheta/2)=formTheta by ring] at cs
  obtain ⟨u,v⟩ := formA_bounds
  rw [formB,show formTan = formA/2 by unfold formA; ring,cs]
  nlinarith [sq_le_sq₀ pos (show (0:ℝ) ≤ 8/1000 by norm_num) |>.mpr
    (show sin (formTheta/2) ≤ 8/1000 by linarith),
    sq_le_sq₀ (show 0 ≤ formA by linarith) (show (0:ℝ) ≤ 1601/100000 by norm_num) |>.mpr v]

theorem form_square (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 4) :
    (983/1000 + 7/1000*x)^2 ≤ 1-formB+formA*x := by
  nlinarith [formB_bound, mul_le_mul_of_nonneg_right formA_bounds.1 hx]

#print axioms form_pi
#print axioms formTheta_bounds
#print axioms form_half_cos
#print axioms formA_bounds
#print axioms formB_bound
#print axioms form_square
end Actual1655.EvenFlux
