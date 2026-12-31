import ChargeLimit.Gamma

/-! An elementary uniqueness statement for a vector of 2-by-2 complex
matrices. The time response and its transports already determine all
four components. No representation-theoretic decomposition is assumed. -/
noncomputable section
open Paper Matrix Complex
namespace ChargeLimit.Physical.Frames
namespace Pauli

abbrev M := Matrix (Fin 2) (Fin 2) ℂ

def basisMap (E : Fin 4 → M) : M →ₗ[ℂ] M where
  toFun U := ∑ μ, (Matrix.trace (sigma μ * U) / 2) • E μ
  map_add' U V := by
    simp only [Matrix.mul_add,Matrix.trace_add,add_div,add_smul,Finset.sum_add_distrib]
  map_smul' b U := by
    simp only [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,mul_div_assoc,
      RingHom.id_apply,Finset.smul_sum,smul_smul]

lemma on_sigma (E : Fin 4 → M) (ν : Fin 4) : basisMap E (sigma ν) = E ν := by
  change (∑ μ, (Matrix.trace (sigma μ * sigma ν) / 2) • E μ) = E ν
  simp [trace_sigma,ite_div,ite_smul]

def normMatrix (B : Spin) : M := B.val * B.valᴴ

lemma expand_norm (B : Spin) :
    normMatrix B = ∑ μ, row B⁻¹ 3 μ • sigma μ := by
  have he := Paper.sigma_transform B 3
  simp only [signs,show sigma 3 = (1 : M) from rfl,Matrix.mul_one] at he
  exact he

def Covariant (E : Fin 4 → M) : Prop :=
  ∀ B : Spin, B.val * E 3 * B.valᴴ = ∑ μ, row B⁻¹ 3 μ • E μ

variable {E : Fin 4 → M}

lemma on_norm (h : Covariant E) (B : Spin) :
    basisMap E (normMatrix B) = B.val * E 3 * B.valᴴ := by
  rw [expand_norm,h B]
  simp only [map_sum,map_smul,on_sigma]

lemma on_one (E : Fin 4 → M) : basisMap E 1 = E 3 := on_sigma E 3

def phase : Spin := ⟨!![I,0;0,-I], by simp [det_fin_two]⟩
def swap : Spin := ⟨!![0,1;-1,0], by simp [det_fin_two]⟩
def shear (t : ℂ) : Spin := ⟨!![1,t;0,1], by simp [det_fin_two]⟩

lemma phase_norm : normMatrix phase = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normMatrix,phase,Matrix.mul_apply,Fin.sum_univ_two]

lemma swap_norm : normMatrix swap = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normMatrix,swap,Matrix.mul_apply,Fin.sum_univ_two]

lemma time_scalar (h : Covariant E) : E 3 = E 3 0 0 • (1 : M) := by
  have hp := on_norm h phase
  have hs := on_norm h swap
  rw [phase_norm,on_one] at hp
  rw [swap_norm,on_one] at hs
  have a := congrArg (fun U : M => U 0 1) hp
  have b := congrArg (fun U : M => U 1 0) hp
  have c := congrArg (fun U : M => U 1 1) hs
  simp [phase,swap,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,mul_right_comm I] at a b c
  have ha : E 3 0 1 = 0 := by linear_combination a / 2
  have hb : E 3 1 0 = 0 := by linear_combination b / 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha,hb,c]

lemma shear_norm (t : ℂ) :
    normMatrix (shear t) = !![1+t*star t,t;star t,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normMatrix,shear,Matrix.mul_apply,Fin.sum_univ_two]

lemma sigma_zero :
    normMatrix (shear 1) - normMatrix (shear (-1)) = (2:ℂ) • sigma 0 := by
  rw [shear_norm,shear_norm]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sigma,pauli]

lemma sigma_one :
    normMatrix (shear (-I)) - normMatrix (shear I) = (2:ℂ) • sigma 1 := by
  rw [shear_norm,shear_norm]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sigma,pauli] <;> ring

lemma sigma_two :
    normMatrix (shear 1) + normMatrix (shear (-1)) - (3:ℂ) • (1:M) = sigma 2 := by
  rw [shear_norm,shear_norm,show sigma 2 = !![1,0;0,-1] from rfl]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]

lemma norm_scalar (h : Covariant E) (B : Spin) :
    basisMap E (normMatrix B) = E 3 0 0 • normMatrix B := by
  rw [on_norm h,time_scalar h,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
  simp [normMatrix]

lemma difference (h : Covariant E) {A B : Spin} {ν : Fin 4}
    (he : normMatrix A - normMatrix B = (2:ℂ) • sigma ν) : E ν = E 3 0 0 • sigma ν := by
  have hc := congrArg (basisMap E) he
  rw [map_sub,map_smul,on_sigma,norm_scalar h,norm_scalar h,← smul_sub,he,smul_comm] at hc
  exact smul_right_injective M (by norm_num : (2:ℂ) ≠ 0) hc.symm

theorem unique (h : Covariant E) (ν : Fin 4) : E ν = E 3 0 0 • sigma ν := by
  fin_cases ν
  · exact difference h sigma_zero
  · exact difference h sigma_one
  · have hc := congrArg (basisMap E) sigma_two
    rw [map_sub,map_add,map_smul,on_sigma,norm_scalar h,norm_scalar h,on_one] at hc
    nth_rw 3 [time_scalar h] at hc
    rw [smul_comm (3:ℂ),← smul_add,← smul_sub,sigma_two] at hc
    exact hc.symm
  · exact time_scalar h

end Pauli
end ChargeLimit.Physical.Frames
