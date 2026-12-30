import TwistedVacuum.Scale

/-! A winding cost beats two cumulative step losses and an ordinary geometric series. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped BigOperators
variable (q : Scale)

theorem exp_geometric : Summable fun s : ℕ => Real.exp (-(s : ℝ)) := by
  have h := summable_geometric_of_lt_one (Real.exp_pos (-1)).le
    (Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num))
  simpa only [← Real.exp_nat_mul,mul_neg_one] using h

theorem Scale.reciprocal : Summable fun s => (q.weight s)⁻¹ := by
  refine exp_geometric.of_nonneg_of_le (fun s => (inv_pos.mpr (q.weight_pos s)).le) ?_
  intro s
  rw [weight,← Real.exp_neg,Real.exp_le_exp,neg_le_neg_iff]
  exact (show (s : ℝ) ≤ (s + 1 : ℝ)^2 by nlinarith [Nat.cast_nonneg (α := ℝ) s]).trans
    (le_mul_of_one_le_left (sq_nonneg _) q.big)

theorem Scale.small : ∀ᶠ s : ℕ in atTop, 2 * (q.B * (s + 1 : ℝ)^2) + s ≤ q.c * q.b^s := by
  have hB := q.pos
  have hb : 0 < q.b := lt_trans zero_lt_one q.growth
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 q.growth
  filter_upwards [eventually_ge_atTop 1,
    ht.eventually (gt_mem_nhds (div_pos q.decay (show 0 < 9 * q.B by positivity)))]
    with s hs he
  have h : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h' := (lt_div_iff₀ (show 0 < 9 * q.B by positivity)).mp he
  rw [div_mul_eq_mul_div] at h'
  have h'' := (div_lt_iff₀ (pow_pos hb s)).mp h'
  have ht' : (s : ℝ) ≤ q.B * (s : ℝ)^2 :=
    (show (s : ℝ) ≤ (s : ℝ)^2 by nlinarith).trans
      (le_mul_of_one_le_left (sq_nonneg _) q.big)
  have hp := mul_le_mul_of_nonneg_left
    (show (s + 1 : ℝ)^2 ≤ 4 * (s : ℝ)^2 by nlinarith) hB.le
  linarith

def Scale.cost (s : ℕ) : ℝ := q.weight s ^ 2 * q.source s

theorem Scale.cost_pos (s : ℕ) : 0 < q.cost s :=
  mul_pos (pow_pos (q.weight_pos s) 2) (q.source_pos s)

theorem Scale.series : Summable q.cost := by
  refine Summable.of_norm_bounded_eventually _ (exp_geometric.mul_left q.B) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [q.small] with s hs
  rw [Real.norm_eq_abs,abs_of_pos (q.cost_pos s),cost,source,weight,mul_left_comm,
    sq,← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ q.pos.le
  exact Real.exp_le_exp.mpr (by linarith)

#print axioms TwistedVacuum.exp_geometric
#print axioms TwistedVacuum.Scale.reciprocal
#print axioms TwistedVacuum.Scale.small
#print axioms TwistedVacuum.Scale.cost
#print axioms TwistedVacuum.Scale.cost_pos
#print axioms TwistedVacuum.Scale.series

end TwistedVacuum
end
