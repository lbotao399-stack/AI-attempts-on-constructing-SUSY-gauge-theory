import ChargeLimit.TailPoints

/-! Express the common rate in torus units with an explicit global
prefactor. The statement also covers the first two distance shells. -/
noncomputable section
open Paper Matrix Filter YM.CF
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tail
attribute [local instance] YM.CF.opCStarAlgebra

def exponent := -Real.log rate/2

lemma exponent_pos : 0 < exponent :=
  half_pos (neg_pos.mpr (Real.log_neg rate_pos rate_lt))

def damp (d : ℕ) : ℝ := Real.exp (-exponent * d)

def prefactor := Real.exp (4 * exponent)

lemma damp_pos (d : ℕ) : 0 < damp d := Real.exp_pos _

lemma damp_mono {a b : ℕ} (h : a ≤ b) : damp b ≤ damp a := by
  rw [damp,damp,Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left (by exact_mod_cast h) (neg_nonpos.mpr exponent_pos.le)

lemma depth_bound (d : ℕ) : rate^depth d ≤ prefactor * damp d := by
  have h : (d:ℝ) ≤ 2*(depth d:ℝ) + 4 := by
    exact_mod_cast (show d ≤ 2*depth d + 4 by unfold depth; omega)
  have hr : Real.log rate = -2 * exponent := by unfold exponent; ring
  have he : rate^depth d = Real.exp ((depth d:ℝ)*Real.log rate) := by
    rw [Real.exp_nat_mul,Real.exp_log rate_pos]
  rw [he,prefactor,damp,← Real.exp_add,Real.exp_le_exp,hr]
  linarith only [mul_le_mul_of_nonneg_left h exponent_pos.le]

lemma depth_mono {d m : ℕ} (h : m ≤ d) : rate^depth d ≤ prefactor * damp m :=
  (depth_bound d).trans (mul_le_mul_of_nonneg_left (damp_mono h) (Real.exp_pos _).le)

end ChargeLimit.Tail
