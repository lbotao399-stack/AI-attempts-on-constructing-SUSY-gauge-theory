import Paper.TargetTests

/-! # Dual indices of a boost, in the exact conventions of the target -/
namespace Paper
open Matrix
noncomputable section
variable (A : SpecialLinearGroup (Fin 2) ℂ)
set_option maxHeartbeats 950000

theorem lorentz_pairing (x y : Fin 4 → ℝ) :
    lorentzForm (lorentz A *ᵥ x) (lorentz A *ᵥ y) = lorentzForm x y := by
  have pol (v w : Fin 4 → ℝ) :
      lorentzForm (v+w) (v+w) = lorentzForm v v + lorentzForm w w + 2 * lorentzForm v w := by
    unfold lorentzForm
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]
    ring
  have h := test_lorentz_form A (x+y)
  rw [Matrix.mulVec_add,pol,pol,test_lorentz_form,test_lorentz_form] at h
  linarith


theorem pauli_hat_injective : Function.Injective hat := by
  intro x y h
  have h0 := congrArg (fun a : Matrix (Fin 2) (Fin 2) ℂ => (a 0 0).re) h
  have h1 := congrArg (fun a : Matrix (Fin 2) (Fin 2) ℂ => (a 1 1).re) h
  have h2 := congrArg (fun a : Matrix (Fin 2) (Fin 2) ℂ => (a 0 1).re) h
  have h3 := congrArg (fun a : Matrix (Fin 2) (Fin 2) ℂ => (a 0 1).im) h
  simp [hat,metric,sigma,pauli,Fin.sum_univ_four] at h0 h1 h2 h3
  funext i
  have h4 : x 2 = y 2 := by linarith
  have h5 : x 3 = y 3 := by linarith
  fin_cases i
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem lorentz_inverse_apply (x : Fin 4 → ℝ) :
    lorentz A⁻¹ *ᵥ (lorentz A *ᵥ x) = x := by
  apply pauli_hat_injective
  have hi : (A⁻¹).val * A.val = 1 := congrArg Subtype.val (inv_mul_cancel A)
  have hj : A.valᴴ * (A⁻¹).valᴴ = 1 := by
    rw [← conjTranspose_mul,hi,conjTranspose_one]
  rw [test_lorentz,test_lorentz,← Matrix.mul_assoc,← Matrix.mul_assoc,hi,
    Matrix.one_mul,Matrix.mul_assoc,hj,Matrix.mul_one]

theorem lorentz_inverse_entry (μ ν : Fin 4) :
    metric μ * metric ν * lorentz A⁻¹ μ ν = lorentz A ν μ := by
  have h := lorentz_pairing A (Pi.single μ 1) (lorentz A⁻¹ *ᵥ Pi.single ν 1)
  have he := lorentz_inverse_apply A⁻¹ (Pi.single ν 1)
  rw [inv_inv] at he
  rw [he] at h
  have hh : metric ν * lorentz A ν μ = metric μ * lorentz A⁻¹ μ ν := by
    simpa [lorentzForm,mulVec,dotProduct,Pi.single_apply] using h
  have hν : metric ν * metric ν = 1 := by unfold metric; split <;> norm_num
  linear_combination -metric ν * hh + lorentz A ν μ * hν


theorem boosted_gamma (ρ : Fin 4) :
    (∑ μ, (lorentz A ρ μ : ℂ) • diracGamma μ) * spinor A⁻¹ =
      spinor A⁻¹ * diracGamma ρ := by
  have h := test_spinor A⁻¹ ρ
  simp_rw [lorentz_inverse_entry A] at h
  exact h.symm

theorem boosted_time_gamma :
    diracGamma 3 * spinor A⁻¹ =
      spinor A⁻¹ * (∑ μ, (lorentz A⁻¹ 3 μ : ℂ) • diracGamma μ) := by
  have h (μ : Fin 4) : metric μ * metric 3 * lorentz A μ 3 = lorentz A⁻¹ 3 μ := by
    simpa only [inv_inv] using lorentz_inverse_entry A⁻¹ μ 3
  have ht := test_spinor A 3
  simp_rw [h] at ht
  have hs (B : SpecialLinearGroup (Fin 2) ℂ) : spinor B⁻¹ * spinor B = 1 := by
    have hi : (B⁻¹).val * B.val = 1 := congrArg Subtype.val (inv_mul_cancel B)
    change blocks (B⁻¹).val 0 0 (B⁻¹⁻¹).valᴴ * blocks B.val 0 0 (B⁻¹).valᴴ = 1
    rw [blocks_mul,inv_inv]
    simp only [Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,← conjTranspose_mul,hi,
      conjTranspose_one]
    simpa only [one_smul] using blocks_scalar 1
  have hs' := hs A⁻¹
  rw [inv_inv] at hs'
  have eq := congrArg (fun X => spinor A⁻¹ * X * spinor A⁻¹) ht
  rw [← Matrix.mul_assoc,hs,Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_assoc,hs',Matrix.mul_one] at eq
  exact eq

end
end Paper
