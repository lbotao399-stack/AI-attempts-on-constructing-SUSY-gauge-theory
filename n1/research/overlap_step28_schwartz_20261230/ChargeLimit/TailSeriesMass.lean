import ChargeLimit.TailKernel

/-! Sum the common radial majorant on the infinite set of shell
numbers. This constant is fixed before choosing the period. -/
noncomputable section
open Paper Matrix Filter YM.CF
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tail
attribute [local instance] YM.CF.opCStarAlgebra

def ray (d : ℕ) := Real.exp (-(exponent/4) * d)

lemma ray_pos (d : ℕ) : 0 < ray d := Real.exp_pos _

lemma ray_mono {m d : ℕ} (h : m ≤ d) : ray d ≤ ray m := by
  rw [ray,ray,Real.exp_le_exp]
  have := exponent_pos
  exact mul_le_mul_of_nonpos_left (by exact_mod_cast h) (neg_nonpos.mpr (by positivity))

lemma pay (d : ℕ) : leg d = ray d * ray d := by
  rw [leg,ray,← Real.exp_add]
  congr 1
  ring

lemma pay_both (d : ℕ) : damp d = leg d * leg d := by
  rw [damp,leg,← Real.exp_add]
  congr 1
  ring

def allowance (d : ℕ) := 192 * ((d:ℝ)+1)^4 * ray d
def total := ∑' d : ℕ, allowance d

lemma allowance_nonneg (d : ℕ) : 0 ≤ allowance d :=
  mul_nonneg (by positivity) (ray_pos _).le

theorem radial : Summable allowance := by
  let t := -(exponent/4)
  have ht : ‖Real.exp t‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_lt_one_iff]
    have := exponent_pos
    exact neg_neg_of_pos (by positivity)
  have hs := summable_pow_mul_geometric_of_norm_lt_one 4 ht
  have h := ((summable_nat_add_iff 1).mpr hs).mul_left (192 / Real.exp t)
  refine h.congr fun d => ?_
  have hl : ray d = Real.exp t ^ d := by rw [← Real.exp_nat_mul,mul_comm]; rfl
  change 192 / Real.exp t * (((d+1:ℕ):ℝ)^4 * Real.exp t ^ (d+1)) = _
  rw [allowance,hl,pow_succ,Nat.cast_add,Nat.cast_one]
  field_simp
  exact pow_succ' _ _

lemma total_pos : 0 < total :=
  radial.tsum_pos allowance_nonneg 0 (mul_pos (by norm_num) (ray_pos _))

end ChargeLimit.Tail
