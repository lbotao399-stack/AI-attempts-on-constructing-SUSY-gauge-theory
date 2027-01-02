import YM.CF.Fock.Salary

/-!
# Normalization of the canonical occupied state at every rank

The compatibility equation makes both pair blocks exact. The determinant
identity for the filled vector then fixes its norm. Its pairing with the
positive pair wave fixes the phase even when two occupied lines are orthogonal.
-/

set_option autoImplicit false
noncomputable section
namespace Paper.Occupied
open YM.CF YM.CF.Fock
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace
attribute [local instance] opCStarAlgebra

variable {n : Type*} [Fintype n] {P J : Op n}

section
variable [DecidableEq n]

omit [DecidableEq n] in
theorem body_eq (hP : IsStarProjection P) (h : P * J = J * Pᵀ) :
    body P J = P * J := by
  rw [body,cc,hP.isSelfAdjoint,mul_assoc,← h,← mul_assoc,hP.isIdempotentElem.eq]

theorem stage_eq (hP : IsStarProjection P) (h : P * J = J * Pᵀ) :
    stage P J = J := by
  have hc : (1-P) * J = J * (1-P)ᵀ := by
    rw [sub_mul,Matrix.transpose_sub,Matrix.transpose_one,mul_sub,one_mul,mul_one,h]
  rw [stage,body_eq hP h,body_eq hP.one_sub hc,sub_mul,one_mul,add_sub_cancel]

end

variable [LinearOrder n]

theorem filled_norm (hP : IsStarProjection P) (h : P * J = J * Pᵀ)
    (hu : J ∈ unitary (Op n)) (hs : Jᵀ = -J) : ‖filled P J‖ = 1 := by
  have he : shrinkV P J = 1 := by
    rw [shrinkV,body_eq hP h,star_mul,hP.isSelfAdjoint,← mul_assoc,
      mul_assoc P J (star J),hu.2,mul_one,hP.isIdempotentElem.eq,add_sub_cancel]
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (show (4 : ℕ) ≠ 0 by decide)).mp
  rw [← determinant_filled hP hs,he,Matrix.det_one,norm_one,one_pow]

theorem filled_sea (hP : IsStarProjection P) (h : P * J = J * Pᵀ)
    (hu : J ∈ unitary (Op n)) (hs : Jᵀ = -J) : Sea P (filled P J) := by
  refine ⟨?_,filled_norm hP h hu hs⟩
  rw [filled,← act_mul,(line_proj hP).isIdempotentElem.eq]

/-- Exact phase pinning of the projected pair wave. -/
theorem sea_scalar (hP : IsStarProjection P) (h : P * J = J * Pᵀ)
    (hu : J ∈ unitary (Op n)) (hs : Jᵀ = -J) :
    inner ℂ (pairWave J) (acts (lineOp P) (pairWave J)) = 1 := by
  rw [← (line_proj hP).isIdempotentElem.eq,act_mul,← act_inner,
    (line_proj hP).isSelfAdjoint,inner_self_eq_norm_sq_to_K]
  rw [show ‖acts (lineOp P) (pairWave J)‖ = 1 from filled_norm hP h hu hs]
  simp


private theorem pf_neg (J : Op n) (s : Finset n) :
    pf (-J) s = (-1 : ℂ) ^ (s.card / 2) * pf J s := by
  have hc : coupl (-J) = (-1 : ℂ) • coupl J := by
    simp [coupl,squareP,Finset.sum_neg_distrib]
  unfold pf pairWave
  rw [WithLp.ofLp_sum,WithLp.ofLp_sum,Finset.sum_apply,Finset.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : s.card = k * 2
  · have he : pairTerm (-J) k = ((-1 : ℂ)^k) • pairTerm J k := by
      rw [pairTerm,pairTerm,hc,smul_pow,act_smul,smul_comm]
    rw [he,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,show s.card / 2 = k by omega]
  · rw [term_degree _ _ _ hk,term_degree _ _ _ hk,mul_zero]

theorem filled_neg {r : ℕ} (hP : IsStarProjection P) (hr : P.trace = (r : ℂ)) (J : Op n) :
    filled P (-J) = ((-1 : ℂ) ^ (r / 2)) • filled P J := by
  obtain ⟨U,s,rfl⟩ := spot_projection P hP
  rw [trace_twist,trace_cut] at hr
  have he : s.card = r := by exact_mod_cast hr
  rw [placed,placed,stratum_pf,stratum_pf,
    show congrC (star U) (-J) = -congrC (star U) J by rw [congrC,congrC,mul_neg,neg_mul],
    pf_neg,smul_smul,he]

/-- Pairing the reference filled state with the negative pair wave. -/
theorem sea_scalar_neg {r : ℕ} (hP : IsStarProjection P) (h : P * J = J * Pᵀ)
    (hu : J ∈ unitary (Op n)) (hs : Jᵀ = -J) (hr : P.trace = (r : ℂ)) :
    inner ℂ (filled P J) (pairWave (-J)) = (-1 : ℂ) ^ (r / 2) := by
  have he : inner ℂ (filled P J) (pairWave (-J)) =
      inner ℂ (pairWave J) (filled P (-J)) := by
    rw [filled,filled,← act_inner,(line_proj hP).isSelfAdjoint]
  rw [he,filled_neg hP hr,inner_smul_right,filled,sea_scalar hP h hu hs,mul_one]

end Paper.Occupied
