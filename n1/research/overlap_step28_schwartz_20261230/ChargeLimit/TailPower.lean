import Paper.Smooth

/-! Dimension-free Lipschitz bound for the noncommuting powers on
the article band. A slight decrease in rate absorbs the position of the hit. -/
noncomputable section
open Paper Matrix Filter YM.CF
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tail
attribute [local instance] YM.CF.opCStarAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {A B : Op n}

def rate : ℝ := 1023/1024

lemma rate_pos : 0 < rate := by norm_num [rate]
lemma rate_lt : rate < 1 := by norm_num [rate]
lemma rho_le : rho ≤ rate := by norm_num [rho,rate]

omit [Nonempty n] in
lemma scaled {c : ℝ} (hc : 0 ≤ c) (A : Op n) : ‖c • A‖ = c * ‖A‖ := by
  rw [norm_smul,Real.norm_of_nonneg hc]

omit [Nonempty n] in
lemma sub_prod (A B H K : Op n) :
    ‖A*H-B*K‖ ≤ ‖A-B‖*‖H‖ + ‖B‖*‖H-K‖ := by
  rw [show A*H-B*K = (A-B)*H+B*(H-K) by noncomm_ring]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

theorem power (ha : ‖A‖ ≤ rho) (hb : ‖B‖ ≤ rho) (k : ℕ) :
    ‖A^k-B^k‖ ≤ 1024 * rate^k * ‖A-B‖ := by
  have hr := rate_pos
  induction k with
  | zero => rw [pow_zero,pow_zero,sub_self,norm_zero]; positivity
  | succ k ih =>
    rw [pow_succ,pow_succ]
    refine (sub_prod _ _ _ _).trans ?_
    have b : ‖B^k‖ ≤ rate^k :=
      (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hb.trans rho_le) _)
    refine (add_le_add (mul_le_mul ih ha (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right b (norm_nonneg _))).trans ?_
    rw [pow_succ]
    exact le_of_eq (by unfold rate rho; ring)

omit [Nonempty n] in
lemma slack_change (ha : Safe A) (hb : Safe B) :
    ‖slack A-slack B‖ ≤ (1/8:ℝ)*‖A-B‖ := by
  rw [slack,slack,sub_sub_sub_cancel_left,← smul_sub,scaled (by norm_num),sq,sq]
  have k := (sub_prod B A B A).trans
    (add_le_add (mul_le_mul_of_nonneg_left hb.bound (norm_nonneg _))
      (mul_le_mul_of_nonneg_right ha.bound (norm_nonneg _)))
  rw [norm_sub_rev B A] at k
  exact (mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ) ≤ 1/256)).trans (le_of_eq (by ring))

end ChargeLimit.Tail
