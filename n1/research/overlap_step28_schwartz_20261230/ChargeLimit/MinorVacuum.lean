import ChargeLimit.SkewPairing
import ChargeLimit.ContactPair
import Paper.Partition

/-! Gaussian identities with the article's orientation for *arbitrary*
alternating field matrices. Compressed matrices need not be normal. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Minor
open Contact
variable {N : ℕ+}

theorem compare {A : FieldOp N} (ha : Aᵀ = -A) :
    ∃ d : ℂ, berezin (gaussian A) = d * massIntegral N ∧
      pfaffian (pairs N) A = d * pfaffian (pairs N) (C N) ∧
      A.det = d^2 * (C N).det := by
  obtain ⟨R,hR⟩ := Skew.congruence (pairs N) ha
  rw [← charge_pairing] at hR
  refine ⟨R.det,?_,?_,?_⟩
  · rw [hR]
    exact (congrArg berezinOn (gaussian_subst R (C N)).symm).trans (berezin_subst _ _)
  · rw [hR,pfaffian_congr]
  · rw [hR,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    unfold C
    ring

theorem orientation {A : FieldOp N} (ha : Aᵀ = -A) :
    berezin (gaussian A) / massIntegral N =
      pfaffian (pairs N) A / pfaffian (pairs N) (C N) := by
  obtain ⟨d,h,hp,_⟩ := compare ha
  rw [h,hp,mul_div_cancel_right₀ _ mass_ne,mul_div_cancel_right₀ _ charge_ne]

theorem determinant {A : FieldOp N} (ha : Aᵀ = -A) :
    (berezin (gaussian A) / massIntegral N)^2 = A.det / (C N).det := by
  obtain ⟨d,h,_,hd⟩ := compare ha
  rw [h,hd,mul_div_cancel_right₀ _ mass_ne,mul_div_cancel_right₀ _ field_unit.ne_zero]

lemma charge_norm (N : ℕ+) : ‖(C N).det‖ = 1 := by
  have he := congrArg (fun A : FieldOp N => ‖A.det‖) (field_square (N:=N))
  change ‖(C N * C N).det‖ = ‖(-1 : FieldOp N).det‖ at he
  rw [Matrix.det_mul,norm_mul,Matrix.det_neg,Matrix.det_one,norm_mul,norm_pow,
    norm_neg,norm_one,one_pow,mul_one] at he
  nlinarith [norm_nonneg (C N).det]

theorem norm_sq {A : FieldOp N} (ha : Aᵀ = -A) :
    ‖berezin (gaussian A) / massIntegral N‖ ^ 2 = ‖A.det‖ := by
  rw [← norm_pow,determinant ha,norm_div,charge_norm,div_one]

end ChargeLimit.Minor
