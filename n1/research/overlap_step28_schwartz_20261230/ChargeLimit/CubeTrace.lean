import ChargeLimit.CubeCurrents

/-! Compute the gamma trace before any contraction with a field.
Both signs in the cancellation use the article's Euclidean convention. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {A B : Kernel}

def contracted (A : Kernel) (r s : Fin 4) : Mat := ∑ μ, gamma μ * A μ r s

def wedge (c : Bool) (r s : Fin 4) : Mat :=
  if r = s then 0 else proj c * (gamma r * gamma s)

lemma gamma_T (c : Bool) (μ r s : Fin 4) :
    gamma μ * T c μ r s = wedge (!c) r s := by
  by_cases h : r = s
  · subst s
    rw [(T_current c).zero,wedge,if_pos rfl,Matrix.mul_zero]
  rw [T_off _ _ h,wedge,if_neg h,← Matrix.mul_assoc,
    ← Bool.not_not c,← proj_slide,Bool.not_not,
    Matrix.mul_assoc,← Matrix.mul_assoc (gamma μ),← Matrix.mul_assoc (gamma μ),
    square,Matrix.one_mul]

def weight (μ r s : Fin 4) : ℂ := if μ = r ∨ μ = s then -1 else 1

lemma gamma_S (c : Bool) (μ r s : Fin 4) :
    gamma μ * S c μ r s = weight μ r s • wedge (!c) r s := by
  rw [← gamma_T c μ,T,weight]
  split <;> simp

lemma weight_sum (h : r ≠ s) : ∑ μ, weight μ r s = 0 := by
  have e (μ) : weight μ r s =
      1 - (if μ = r then 2 else 0) - (if μ = s then 2 else 0) := by
    by_cases hr : μ = r
    · subst μ
      norm_num [weight,h]
    by_cases hs : μ = s
    · subst μ
      norm_num [weight,Ne.symm h]
    simp [weight,hr,hs]
  simp_rw [e]
  simp [Finset.sum_sub_distrib]
  norm_num

theorem contracted_S (c : Bool) (r s : Fin 4) : contracted (S c) r s = 0 := by
  by_cases h : r = s
  · subst s
    simp only [contracted,(S_current c).zero,Matrix.mul_zero,Finset.sum_const_zero]
  simp only [contracted,gamma_S,← Finset.sum_smul,weight_sum h,zero_smul]

theorem contracted_T (c : Bool) (r s : Fin 4) :
    contracted (T c) r s = (4:ℂ) • wedge (!c) r s := by
  simp only [contracted,gamma_T,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  norm_cast

end ChargeLimit.Cube
