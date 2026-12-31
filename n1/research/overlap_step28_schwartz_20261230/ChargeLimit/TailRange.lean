import ChargeLimit.TailReserve

/-! A volume-free estimate on the whole marked kernel. The two
component sets can be arbitrary subsets at prescribed distances from the root. -/
noncomputable section
open Paper Matrix Filter YM.CF
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tail
attribute [local instance] YM.CF.opCStarAlgebra

open Equation (Edge)
variable {N : ℕ+} {V : GaugeField N} {cut : Lattice N} {e : Edge N} {r : Bool} {a : Fin 3}

variable {w : Weight N} {U : GaugeField (N*2)}

theorem leg_sum (x : Lattice N) (B : Finset (Component N)) {m : ℕ}
    (hf : ∀ q ∈ B, m ≤ distance q.1 x) :
    ∑ q ∈ B, leg (distance q.1 x) ≤ total * ray m := by
  rw [mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_subset x B) (ray_pos m).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  rw [pay]
  exact mul_le_mul_of_nonneg_right (ray_mono (hf q hq)) (ray_pos _).le

theorem derivative_sum (r : Bool) (cut : Lattice N) (x : Lattice N)
    (j : Fin 4) (a : Fin 3) (h : w.density U ≠ 0)
    (B F : Finset (Component N)) {m n : ℕ}
    (hb : ∀ p ∈ B, m ≤ distance p.1 x) (hf : ∀ q ∈ F, n ≤ distance q.1 x) :
    ∑ p ∈ B, ∑ q ∈ F,
      ‖Equation.dirac r cut (fermionLinks U) (Equation.coarse r x j) a p q‖ ≤
        derivativeCost a * (ray m * ray n) := by
  refine (Finset.sum_le_sum (s:=B) (fun p _ =>
    Finset.sum_le_sum (s:=F) (fun q _ => rooted_bound r cut x j a h p q))).trans ?_
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  have l := mul_le_mul (leg_sum x B hb) (leg_sum x F hf)
    (Finset.sum_nonneg fun _ _ => (leg_pos _).le) (mul_pos total_pos (ray_pos _)).le
  have hp := mul_nonneg (cost_nonneg a) prefactor_pos.le
  refine (mul_le_mul_of_nonneg_left l hp).trans ?_
  unfold derivativeCost
  exact le_of_eq (by ring)

theorem derivative_rows (r : Bool) (cut : Lattice N) (x : Lattice N)
    (j : Fin 4) (a : Fin 3) (h : w.density U ≠ 0)
    (B : Finset (Component N)) {m : ℕ} (hb : ∀ p ∈ B, m ≤ distance p.1 x) :
    ∑ p ∈ B, ∑ q, ‖Equation.dirac r cut (fermionLinks U) (Equation.coarse r x j) a p q‖ ≤
      derivativeCost a * ray m := by
  simpa only [show ray 0 = 1 by simp [ray],mul_one] using
    derivative_sum r cut x j a h B Finset.univ hb (fun _ _ => Nat.zero_le _)

end ChargeLimit.Tail
