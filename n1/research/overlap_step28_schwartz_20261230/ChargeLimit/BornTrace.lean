import ChargeLimit.BornBlade
import ChargeLimit.CubeTrace

/-! Trace cancellation for a full unprojected bivector. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Born
open Cube
variable {x : Space} {k l i j : Fin 4}

lemma sandwich_sign (h : k ≠ l) (μ : Fin 4) :
    gamma μ * (gamma k * gamma l) * gamma μ =
      weight μ k l • (gamma k * gamma l) := by
  by_cases hk : μ = k
  · subst μ
    rw [cancel,skew h.symm,weight,if_pos (Or.inl rfl),neg_one_smul]
  by_cases hl : μ = l
  · subst μ
    rw [Matrix.mul_assoc,cancel',skew h.symm,weight,if_pos (Or.inr rfl),neg_one_smul]
  rw [weight,if_neg (not_or.mpr ⟨hk,hl⟩),one_smul,← Matrix.mul_assoc,skew hk,
    neg_mul,Matrix.mul_assoc (gamma k),skew hl,mul_neg,neg_neg,← Matrix.mul_assoc,cancel']

theorem sandwich_sum (h : k ≠ l) :
    ∑ μ, gamma μ * (gamma k * gamma l) * gamma μ = 0 := by
  simp only [sandwich_sign h,← Finset.sum_smul,weight_sum h,zero_smul]

lemma weighted_left (x : Space) (A B : Mat) :
    ∑ i, coord x i • (gamma i * A * B) = slash x * A * B := by
  simp only [slash,Matrix.sum_mul,Matrix.smul_mul]

lemma weighted_right (x : Space) (A : Mat) :
    ∑ i, coord x i • (A * gamma i) = A * slash x := by
  simp only [slash,Matrix.mul_sum,Matrix.mul_smul]

lemma weighted (x : Space) (F : Fin 4 → Mat) (c d : ℂ) :
    ∑ μ, (c * coord x μ * d) • F μ =
      (c*d) • ∑ μ, coord x μ • F μ := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [smul_smul,mul_right_comm]

end ChargeLimit.Born
