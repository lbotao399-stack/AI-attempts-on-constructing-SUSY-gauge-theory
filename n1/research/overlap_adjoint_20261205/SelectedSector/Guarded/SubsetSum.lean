import Guarded.Price

/-! Sum over distinct new physical edges. Their number is controlled by the complete guard set, irrespective of how often an edge was used. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

open scoped ENNReal
variable {J : Type} (V : Finset J) {q : ℝ} (hq : 0 ≤ q)

theorem powerset_formula (a : ℝ≥0∞) :
    (∑ U ∈ V.powerset, a^U.card) = (1+a)^V.card := by
  simpa only [Finset.prod_const] using (Finset.prod_one_add (f := fun _ : J => a) V).symm

include hq in
theorem subset_bound :
    (∑ U ∈ V.powerset, (ENNReal.ofReal q)^U.card) ≤
      ENNReal.ofReal (Real.exp (q * V.card)) := by
  rw [powerset_formula,← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one hq,
    ← ENNReal.ofReal_pow (add_nonneg zero_le_one hq),mul_comm q,Real.exp_nat_mul]
  apply ENNReal.ofReal_le_ofReal
  exact pow_le_pow_left₀ (by positivity)
    (by rw [add_comm]; exact Real.add_one_le_exp q) _

variable {T : Type} {n : ℕ} [DecidableEq J] (g : Fin n → Record T J) (old : Finset J)
    (μ : ℝ) (f : picks g → ℝ≥0∞) (B : ℝ≥0∞)

theorem grouped :
    (∑ b, ENNReal.ofReal (Real.exp (μ*((fresh g old b).card:ℝ))) * f b) =
    ∑ U ∈ (guards g \ old).powerset, ENNReal.ofReal (Real.exp (μ*(U.card:ℝ))) *
      ∑ b ∈ fiber g old U, f b := by
  have e : ∀ b ∈ Finset.univ, fresh g old b ∈ (guards g \ old).powerset :=
    fun b _ => Finset.mem_powerset.mpr (available g old b)
  rw [← Finset.sum_fiberwise_of_maps_to e]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [(Finset.mem_filter.mp hb).2]

include hq in
theorem grouped_price (bound : ∀ U, Disjoint old U →
    ENNReal.ofReal (Real.exp (μ*(U.card:ℝ))) * (∑ b ∈ fiber g old U, f b) ≤
      (ENNReal.ofReal q)^U.card * B) :
    (∑ b, ENNReal.ofReal (Real.exp (μ*((fresh g old b).card:ℝ))) * f b) ≤
      ENNReal.ofReal (Real.exp (q * (guards g \ old).card)) * B := by
  rw [grouped]
  refine le_trans ?_ (mul_le_mul_left (subset_bound (guards g \ old) hq) _)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun U hU => bound U (Finset.disjoint_left.mpr fun j h hj => ?_)
  exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU hj)).2 h

end
end XuGap.Guarded
#print axioms XuGap.Guarded.powerset_formula
#print axioms XuGap.Guarded.subset_bound
#print axioms XuGap.Guarded.grouped
#print axioms XuGap.Guarded.grouped_price
