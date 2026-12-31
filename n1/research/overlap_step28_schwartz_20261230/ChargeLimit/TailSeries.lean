import ChargeLimit.TailPower

/-! Uniform estimate on the difference of the two full remainders,
summed after the subtraction and before the derivative. -/
noncomputable section
open Paper Matrix Filter YM.CF
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tail
attribute [local instance] YM.CF.opCStarAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {A B : Op n}

def rem (A : Op n) (k : ℕ) := rsEval A - rsApprox A k

lemma term (ha : Safe A) (hb : Safe B) (k : ℕ) :
    ‖rsTerm A k - rsTerm B k‖ ≤ rate^k * (128 * ‖A-B‖) := by
  rw [rsTerm,rsTerm,← smul_sub,norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (SignScalar.c_norm _)).trans ?_
  have hr := rate_pos
  refine (power ha.good hb.good k).trans
    ((mul_le_mul_of_nonneg_left (slack_change ha hb) (by positivity)).trans ?_)
  exact le_of_eq (by ring)

lemma residual (ha : Safe A) (k : ℕ) :
    HasSum (fun i : ℕ => rsTerm A (i+k)) (rem A k) := by
  have hs := (rs_sum (ha.good.trans_lt rho_lt)).summable
  have h := hs.sum_add_tsum_nat_add k
  rw [rem,rsEval,rsApprox,← h,add_sub_cancel_left]
  exact ((summable_nat_add_iff k).mpr hs).hasSum

lemma rem_bound (ha : Safe A) (k : ℕ) :
    ‖rem A k‖ ≤ rate^k * 512 := by
  refine (rs_tail k ha.good rho_lt).trans ?_
  rw [show (1-rho)⁻¹ = 512 by norm_num [rho]]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ rho_pos.le rho_le _) (by norm_num)

theorem rem_change (ha : Safe A) (hb : Safe B) (k : ℕ) :
    ‖rem A k - rem B k‖ ≤ rate^k * (131072 * ‖A-B‖) := by
  have he := (residual ha k).sub (residual hb k)
  have hr := rate_pos
  have ht := (summable_nat_add_iff k).mpr
    (summable_geometric_of_lt_one hr.le rate_lt)
  have hs := ht.mul_right (128 * ‖A-B‖)
  have hn := hs.of_nonneg_of_le (fun i : ℕ => norm_nonneg (rsTerm A (i+k) - rsTerm B (i+k)))
    (fun i => term ha hb (i+k))
  rw [← he.tsum_eq]
  refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum
    (fun i => term ha hb (i+k)) hs).trans ?_)
  simp only [pow_add,tsum_mul_right,tsum_geometric_of_lt_one hr.le rate_lt]
  rw [show (1-rate)⁻¹ = 1024 by norm_num [rate]]
  exact le_of_eq (by ring)

end ChargeLimit.Tail
