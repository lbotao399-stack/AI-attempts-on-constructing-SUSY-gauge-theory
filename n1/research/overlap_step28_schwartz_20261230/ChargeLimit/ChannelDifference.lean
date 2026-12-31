import ChargeLimit.ChannelBasis

/-! The second basis vector contracts an alternating field to F_{μν} γ_ν. Both orientations are included. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

lemma force_here (c : Bool) (h : r ≠ s) :
    force c r r s = (1/2:ℂ) • (proj c * gamma s) := by
  simp only [force,Pi.smul_apply,Pi.sub_apply]
  rw [T,if_pos (Or.inl rfl),S_off c r h,
    Matrix.mul_assoc (gamma r),skew h.symm,Matrix.mul_neg,← Matrix.mul_assoc (gamma r),
    square,Matrix.one_mul,Matrix.mul_neg,neg_neg,sub_neg_eq_add,← two_smul ℂ,smul_smul]
  norm_num

lemma force_else (c : Bool) (h : μ ≠ r) (k : μ ≠ s) :
    force c μ r s = 0 := by
  simp [force,T,h,k]

theorem difference (c : Bool) (μ r s : Fin 4) :
    T c μ r s - S c μ r s =
      (2:ℂ) • ((if μ = r then proj c * gamma s else 0) -
                 (if μ = s then proj c * gamma r else 0)) := by
  have h : T c μ r s - S c μ r s = (4:ℂ) • force c μ r s := by
    simp only [force,Pi.smul_apply,Pi.sub_apply,smul_smul]
    norm_num
  rw [h]
  by_cases hrs : r = s
  · subst s; rw [(force_current c).zero,smul_zero,sub_self,smul_zero]
  by_cases hm : μ = r
  · subst μ
    rw [force_here c hrs,if_pos rfl,if_neg hrs,sub_zero,smul_smul]
    norm_num
  by_cases hn : μ = s
  · subst μ
    rw [(force_current c).skew s s r,force_here c (Ne.symm hrs),if_neg hm,
      if_pos rfl,zero_sub,smul_neg,smul_neg,smul_smul]
    norm_num
  rw [force_else c hm hn,if_neg hm,if_neg hn,sub_zero,smul_zero,smul_zero]

end ChargeLimit.Channel
