import ChargeLimit.CenterMatrix

/-! The right derivative of a skew form and its local C contraction.
This fixes the sign of the unpaired overlap slot. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

def row (M : FieldOp N) (i : Component N) : Grassmann N :=
  ∑ q, M i q • gluino q

theorem slope (h : Mᵀ = -M) (i : Component N) :
    slopeForm M i = -row M i := by
  rw [slopeForm,Finset.smul_sum,row,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [transpose_entry h i q,smul_smul,
    show (1/2:ℂ) * (-M i q - M i q) = -(M i q) from by ring,neg_smul]
  rfl

lemma row_sum (D : FieldOp N) (i : Component N) :
    (∑ p, C N p i • row (C N * D) p) = row D i := by
  simp only [row,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  calc
    _ = -(∑ p, (C N * D) p q * C N i p) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ => by rw [skew i p,neg_mul,mul_comm]
    _ = _ := by rw [contracted,neg_neg]

theorem form_delta (h : (C N * D)ᵀ = -(C N * D)) (i : Component N) :
    delta i (form (C N * D)) = -row D i := by
  rw [delta_eq]
  simp only [deriv_form,slope h,smul_neg,Finset.sum_neg_distrib,row_sum]

end ChargeLimit.Center
