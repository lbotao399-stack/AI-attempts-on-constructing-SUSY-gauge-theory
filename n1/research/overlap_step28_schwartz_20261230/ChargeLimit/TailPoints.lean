import ChargeLimit.TailLocal

/-! Uniform estimates for both overlap entries and their physical
link derivatives, indexed by a common row radius. -/
noncomputable section
open Paper Matrix Filter YM.CF
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tail
attribute [local instance] YM.CF.opCStarAlgebra

open Equation (Edge)
variable {N : ℕ+} {V : GaugeField N} {cut : Lattice N} {e : Edge N} {r : Bool} {a : Fin 3}

def depth (d : ℕ) := d/2-1

lemma depth_far {d : ℕ} (hd : 2 ≤ d) : 1+depth d*2 < d := by
  unfold depth
  omega

lemma rate_compare (d : ℕ) : rho^d ≤ rate^d :=
  pow_le_pow_left₀ rho_pos.le rho_le d

theorem ordinary (cut : Lattice N) (h : Regular V) (p q : Component N) :
    ‖overlap cut V p q‖ ≤ 256 * rate^(depth (distance p.1 q.1)) := by
  by_cases h₂ : 2 ≤ distance p.1 q.1
  · exact (entry_far cut V h p q h₂).trans
      (mul_le_mul_of_nonneg_left (rate_compare _) (by norm_num))
  have d : depth (distance p.1 q.1) = 0 := by unfold depth; omega
  rw [d,pow_zero,mul_one]
  exact (entry_near cut V h p q).trans (by norm_num)

theorem endpoint (cut : Lattice N) (x : Lattice N) (j : Fin 4)
    (h : path r (Equation.coarse r x j) a V) (p q : Component N) :
    ‖Equation.dirac r cut V (Equation.coarse r x j) a p q‖ ≤
      cost a * rate^(depth (distance p.1 x)) := by
  apply local_bound cut h p q
  by_cases hd : 2 ≤ distance p.1 x
  · exact .inr (.inl (rooted r x j p.1 (depth_far hd)))
  left
  unfold depth
  omega

theorem across (cut : Lattice N) (h : path r e a V) (p q : Component N) :
    ‖Equation.dirac r cut V e a p q‖ ≤ cost a * rate^(depth (distance p.1 q.1)) := by
  apply local_bound cut h p q
  by_cases hd : 2 ≤ distance p.1 q.1
  · exact .inr (.inr (depth_far hd))
  left
  unfold depth
  omega

end ChargeLimit.Tail
