import ChargeLimit.MinorPhysical

/-! A norm-seven bound for the mass minus one Wilson operator. Each
direction's increment differs from the identity by a unitary. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Pressure
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open YM.CF
variable (W : WilsonFrame n)

lemma step_unit (i : Fin 4) : star (1 - W.inc i) * (1 - W.inc i) = 1 := by
  rw [star_sub,star_one,sub_mul,one_mul,mul_sub,mul_one,W.self_inc]
  abel

lemma wilson_rewrite :
    W.H0 = (3:ℕ) • (1 : Op n) - ∑ i, (1 - W.inc i) := by
  rw [WilsonFrame.H0,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin]
  abel

theorem norm_seven [Nonempty n] : ‖W.H0‖ ≤ 7 := by
  rw [wilson_rewrite]
  refine (norm_sub_le _ _).trans ?_
  have h (i : Fin 4) : ‖1 - W.inc i‖ = 1 := Minor.norm_of_unitary (step_unit W i)
  refine (add_le_add norm_nsmul_le (norm_sum_le _ _)).trans ?_
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,norm_one]
  norm_num

lemma step_sub (i : Fin 4) :
    W.inc i - star (W.inc i) = W.gamma i * W.T i - W.gamma i * star (W.T i) := by
  rw [W.star_inc,WilsonFrame.inc,WilsonFrame.diff,Algebra.mul_smul_comm,mul_sub]
  module

theorem skew_wilson :
    W.H0 - star W.H0 = ∑ i, (W.gamma i * W.T i - W.gamma i * star (W.T i)) := by
  simp only [WilsonFrame.H0,star_add,star_neg,star_one,star_sum,← step_sub,
    Finset.sum_sub_distrib]
  abel

lemma spin_shift_unit (i : Fin 4) : star (W.gamma i * W.T i) * (W.gamma i * W.T i) = 1 := by
  rw [star_mul,(W.gammaSA i).star_eq,Matrix.mul_assoc,← Matrix.mul_assoc (W.gamma i),
    W.gammaSq,one_mul]
  exact (W.shiftU i).1

lemma spin_back_unit (i : Fin 4) :
    star (W.gamma i * star (W.T i)) * (W.gamma i * star (W.T i)) = 1 := by
  rw [star_mul,(W.gammaSA i).star_eq,Matrix.mul_assoc,← Matrix.mul_assoc (W.gamma i),
    W.gammaSq,one_mul,star_star]
  exact (W.shiftU i).2

end ChargeLimit.Pressure
