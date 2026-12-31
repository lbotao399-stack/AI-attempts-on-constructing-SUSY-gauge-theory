import ChargeLimit.MinorWords

/-! Unitary substitutions preserve the absolute bound. The substitution
acts by a transpose congruence, even for complex bases. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Minor
open Contact
variable {N : ℕ+}
variable {n : Type} [Fintype n] [DecidableEq n]
open scoped Matrix.Norms.L2Operator

lemma unit_transpose {U : Matrix n n ℂ} (hu : U * star U = 1) : star Uᵀ * Uᵀ = 1 := by
  have he := congrArg Matrix.transpose hu
  rw [Matrix.transpose_mul,Matrix.transpose_one] at he
  exact he

lemma unit_det {U : Matrix n n ℂ} (hu : star U * U = 1) : ‖U.det‖ = 1 := by
  have he := congrArg (fun M : Matrix n n ℂ => ‖M.det‖) hu
  change ‖(Uᴴ * U).det‖ = ‖(1 : Matrix n n ℂ).det‖ at he
  rw [Matrix.det_mul,Matrix.det_conjTranspose,norm_mul,norm_star,Matrix.det_one,norm_one] at he
  nlinarith [norm_nonneg U.det]

lemma pullback {A R : FieldOp N} (ha : Aᵀ = -A) (h : ‖A‖ ≤ 1)
    (hr : star R * R = 1) (hr' : R * star R = 1) :
    (Rᵀ * A * R)ᵀ = -(Rᵀ * A * R) ∧ ‖Rᵀ * A * R‖ ≤ 1 := by
  constructor
  · rw [Matrix.transpose_mul,Matrix.transpose_mul,transpose_transpose,ha,
      Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  apply (Matrix.l2_opNorm_mul _ _).trans
  rw [norm_of_unitary hr,mul_one]
  apply (Matrix.l2_opNorm_mul _ _).trans
  rwa [norm_of_unitary (unit_transpose hr'),one_mul]

theorem unitary_words {A U : FieldOp N} (ha : Aᵀ = -A) (h : ‖A‖ ≤ 1)
    (hu : U * star U = 1) (l : List (Component N)) :
    ‖value A (Paper.subst U (word l))‖ ≤ 1 := by
  have hR : star (star U) * star U = 1 := by rwa [star_star]
  have hR' : star U * star (star U) = 1 := by
    rw [star_star]
    exact Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_unitaryGroup_iff.mpr hu)
  obtain ⟨ha',h'⟩ := pullback ha h hR hR'
  have he := berezin_subst (star U) (gaussianOn A * Paper.subst U (word l))
  rw [map_mul,gaussian_subst,Paper.subst_comp,hu,Paper.subst_one] at he
  have hb := word_bound ha' h' l
  change ‖berezinOn (gaussianOn _ * word l) / massIntegral N‖ ≤ 1 at hb
  rw [he,mul_div_assoc,norm_mul,unit_det hR,one_mul] at hb
  exact hb

end ChargeLimit.Minor
