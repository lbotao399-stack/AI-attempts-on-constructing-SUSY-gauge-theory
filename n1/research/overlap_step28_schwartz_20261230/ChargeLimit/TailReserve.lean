import ChargeLimit.TailSum

/-! Keep an exponential reserve in the distance from the external set.
The other endpoint of the differentiated overlap is summed without restriction. -/
noncomputable section
open Paper Matrix Filter YM.CF
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tail
attribute [local instance] YM.CF.opCStarAlgebra

open Equation (Edge)
variable {N : ℕ+} {V : GaugeField N} {cut : Lattice N} {e : Edge N} {r : Bool} {a : Fin 3}

lemma leg_le (d : ℕ) : leg d ≤ ray d := by
  have h : ray d ≤ 1 := (ray_mono (Nat.zero_le d)).trans (by simp [ray])
  rw [pay]
  exact mul_le_of_le_one_left (ray_pos _).le h

lemma damp_le {d m : ℕ} (h : m ≤ d) : damp d ≤ ray m * ray d := by
  rw [pay_both]
  exact mul_le_mul ((leg_le d).trans (ray_mono h)) (leg_le d)
    (leg_pos _).le (ray_pos _).le

def ordinaryCost := 256 * prefactor * total
def derivativeCost (a : Fin 3) := cost a * prefactor * (total * total)

lemma prefactor_pos : 0 < prefactor := Real.exp_pos _
lemma ordinaryCost_pos : 0 < ordinaryCost := by
  have := prefactor_pos
  have := total_pos
  unfold ordinaryCost
  positivity

lemma derivativeCost_nonneg (a : Fin 3) : 0 ≤ derivativeCost a :=
  mul_nonneg (mul_nonneg (cost_nonneg _) prefactor_pos.le)
    (mul_nonneg total_pos.le total_pos.le)

theorem ordinary_sum (cut : Lattice N) (h : Regular V) (p : Component N)
    (B : Finset (Component N)) {m : ℕ}
    (hf : ∀ q ∈ B, m ≤ distance q.1 p.1) :
    ∑ q ∈ B, ‖overlap cut V p q‖ ≤ ordinaryCost * ray m := by
  have hp := prefactor_pos
  calc
    _ ≤ ∑ q ∈ B, 256 * prefactor * (ray m * ray (distance q.1 p.1)) := by
      refine Finset.sum_le_sum fun q hq => ?_
      refine (overlap_bound cut h p q).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hc : distance p.1 q.1 = distance q.1 p.1 :=
        YM.Lattice.separation_comm p.1 q.1
      rw [hc]
      exact damp_le (hf q hq)
    _ = 256 * prefactor * (∑ q ∈ B, ray (distance q.1 p.1)) * ray m := by
      rw [← Finset.mul_sum,← Finset.mul_sum]
      ring
    _ ≤ _ := by
      have hr := ray_pos m
      unfold ordinaryCost
      gcongr
      exact sum_subset p.1 B

end ChargeLimit.Tail
