import LorentzDual

/-! # Causal separation of two spacetime cuts
This estimate uses the time orientation of SL(2,C), without a choice
of coordinates for the boost axis or a spectral assumption. -/
namespace Paper
open Matrix
noncomputable section
variable (A : SpecialLinearGroup (Fin 2) ℂ)
set_option maxHeartbeats 1300000

theorem boost_time_nonneg : 0 ≤ lorentz A 3 3 := by
  simp [lorentz,metric,sigma,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  simp only [← pow_two]
  positivity

theorem charge_space_nonpos (x : Fin 4 → ℝ) (hx : x 3 = 0) : lorentzForm x x ≤ 0 := by
  simp [lorentzForm,metric,Fin.sum_univ_four,hx]
  linarith only [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]

theorem charge_time_polar (x y : Fin 4 → ℝ) (r s : ℝ) :
    lorentzForm (r • x - s • y) (r • x - s • y) =
      r^2 * lorentzForm x x - 2*r*s * lorentzForm x y + s^2 * lorentzForm y y := by
  unfold lorentzForm
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem boost_causal_time (x : Fin 4 → ℝ) (hx : 0 ≤ lorentzForm x x) :
    x 3 * x 3 ≤ 2 * lorentz A⁻¹ 3 3 * x 3 * (lorentz A *ᵥ x) 3 := by
  let u : Fin 4 → ℝ := Pi.single 3 1
  let y := lorentz A⁻¹ *ᵥ u
  have ht : y 3 = lorentz A⁻¹ 3 3 := by simp [y,u]
  have hy : lorentzForm y y = 1 := by
    unfold y
    rw [test_lorentz_form]
    simp [u,lorentzForm,metric,Pi.single_apply]
  have hp : lorentzForm x y = (lorentz A *ᵥ x) 3 := by
    rw [← lorentz_pairing A]
    have he : lorentz A *ᵥ y = u := by simpa only [inv_inv] using lorentz_inverse_apply A⁻¹ u
    rw [he]
    simp [u,lorentzForm,Pi.single_apply,metric]
  have h := charge_space_nonpos (y 3 • x - x 3 • y) (by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_comm,sub_self])
  rw [charge_time_polar,hy,hp,ht] at h
  linarith only [h,mul_nonneg (sq_nonneg (lorentz A⁻¹ 3 3)) hx]

theorem boost_future (x : Fin 4 → ℝ) (hx : 0 ≤ lorentzForm x x) (ht : 0 < x 3) :
    x 3 ≤ 2 * lorentz A⁻¹ 3 3 * (lorentz A *ᵥ x) 3 := by
  apply le_of_mul_le_mul_right _ ht
  simpa only [mul_assoc,mul_left_comm,mul_comm] using boost_causal_time A x hx

theorem boost_past (x : Fin 4 → ℝ) (hx : 0 ≤ lorentzForm x x) (ht : x 3 < 0) :
    2 * lorentz A⁻¹ 3 3 * (lorentz A *ᵥ x) 3 ≤ x 3 := by
  by_contra! h
  have h1 := mul_lt_mul_of_neg_right h ht
  linarith only [boost_causal_time A x hx,h1]

end
end Paper
