import ChargeLimit.MinorDrop
import ChargeLimit.MinorDet

/-! The squared Euclidean norm gives an exact accounting for the
two components removed from a contraction. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Minor
open Contact
variable {N : ℕ+}
variable {n : Type} [Fintype n] [DecidableEq n]
open scoped Matrix.Norms.L2Operator

def energy (v : n → ℂ) := ∑ i, ‖v i‖^2

lemma energy_iff {A : Matrix n n ℂ} :
    ‖A‖ ≤ 1 ↔ ∀ v : n → ℂ, energy (A *ᵥ v) ≤ energy v := by
  constructor
  · intro h v
    have he := (l2_opNorm_mulVec A (WithLp.toLp 2 v)).trans
      (mul_le_of_le_one_left (norm_nonneg _) h)
    have hs := pow_le_pow_left₀ (norm_nonneg _) he 2
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at hs
    exact hs
  intro h
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  exact h v.ofLp

lemma drop_apply (p : n) (v : n → ℂ) (i : n) :
    (drop p *ᵥ v) i = if i = p then 0 else v i := by
  rw [drop,Matrix.mulVec_diagonal]
  split_ifs <;> simp

lemma drop_energy (p : n) (v : n → ℂ) :
    energy (drop p *ᵥ v) + ‖v p‖^2 = energy v := by
  have e : ‖v p‖^2 = ∑ i, if i = p then ‖v i‖^2 else 0 := by simp
  rw [e,energy,energy,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [drop_apply]; split_ifs <;> simp

lemma drop_bound (p : n) (v : n → ℂ) : energy (drop p *ᵥ v) ≤ energy v :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (drop_energy p v)

lemma compress_eval (A : Matrix n n ℂ) (p : n) (v : n → ℂ) :
    compress p A *ᵥ v = drop p *ᵥ (A *ᵥ (drop p *ᵥ v)) := by
  rw [compress,show (drop p)ᵀ = drop p from diagonal_transpose _,mulVec_mulVec,mulVec_mulVec]

end ChargeLimit.Minor
