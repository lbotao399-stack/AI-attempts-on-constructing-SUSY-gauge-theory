import ChargeLimit.TailDecay
import ChargeLimit.TailSwap

/-! Exponential decay of the actual overlap, and of both legs of the
differentiated kernel measured from either orientation of its physical root. -/
noncomputable section
open Paper Matrix Filter YM.CF
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tail
attribute [local instance] YM.CF.opCStarAlgebra

open Equation (Edge)
variable {N : ℕ+} {V : GaugeField N} {cut : Lattice N} {e : Edge N} {r : Bool} {a : Fin 3}

variable {w : Weight N} {U : GaugeField (N*2)}

def leg (d : ℕ) := Real.exp (-(exponent/2) * d)

lemma leg_pos (d : ℕ) : 0 < leg d := Real.exp_pos _

lemma leg_mono {m d : ℕ} (h : m ≤ d) : leg d ≤ leg m := by
  rw [leg,leg,Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left (by exact_mod_cast h) (neg_nonpos.mpr (half_pos exponent_pos).le)

lemma two_legs {b d : ℕ} (hd : b ≤ d) : damp d ≤ leg d * leg b := by
  rw [damp,leg,leg,← Real.exp_add,Real.exp_le_exp]
  have : (b:ℝ) ≤ d := by exact_mod_cast hd
  linarith only [mul_le_mul_of_nonneg_left this exponent_pos.le]

theorem overlap_bound (cut : Lattice N) (h : Regular V) (p q : Component N) :
    ‖overlap cut V p q‖ ≤ 256 * prefactor * damp (distance p.1 q.1) := by
  rw [mul_assoc]
  exact (ordinary cut h p q).trans
    (mul_le_mul_of_nonneg_left (depth_bound _) (by norm_num))

theorem rooted_bound (r : Bool) (cut : Lattice N) (x : Lattice N) (j : Fin 4) (a : Fin 3)
    (h : w.density U ≠ 0) (p q : Component N) :
    ‖Equation.dirac r cut (fermionLinks U) (Equation.coarse r x j) a p q‖ ≤
      cost a * prefactor * (leg (distance p.1 x) * leg (distance q.1 x)) := by
  let e := Equation.coarse r x j
  let D := Equation.dirac r cut (fermionLinks U) e a
  have ht : path r e a (fermionLinks U) := Equation.admitted r e a h
  have hs : (onSpin chargeConj * D)ᵀ = -(onSpin chargeConj * D) :=
    Equation.kernel_skew r cut e a h
  have h₁ := endpoint cut x j ht p q
  have h₂ : ‖D p q‖ ≤ cost a * rate^(depth (distance q.1 x)) :=
    (swap hs p q).le.trans (endpoint cut x j ht (partner q) (partner p))
  have hp : 0 ≤ prefactor := (Real.exp_pos _).le
  rw [mul_assoc]
  rcases le_total (distance q.1 x) (distance p.1 x) with l|l
  · refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (cost_nonneg a))
    exact (depth_bound _).trans (mul_le_mul_of_nonneg_left (two_legs l) hp)
  rw [mul_comm (leg _)]
  refine h₂.trans (mul_le_mul_of_nonneg_left ?_ (cost_nonneg a))
  exact (depth_bound _).trans (mul_le_mul_of_nonneg_left (two_legs l) hp)

end ChargeLimit.Tail
