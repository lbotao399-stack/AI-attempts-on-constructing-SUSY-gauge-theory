import ColumnWeights.Endpoints

/-! Combine row and column sums with the direction weight based at the same fixed coordinate in both terms. -/
namespace XuGap.ColumnWeights
noncomputable section
open scoped BigOperators

open WindowJets (marked Bounds)
open WickJets (priced)
open Matrix Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N k : ℕ} {x : E} {t D ρ B : ℝ}
    {G I : Type} [Fintype G] [Fintype I] {d : G → G → ℝ} {τ : G → ℝ}
    {U : E → Matrix G G ℝ} {L : Matrix G G ℝ}

theorem pair_sum (p : Bounds d ρ L B) (g : WindowJets.Geometry d)
    (i : G) (f h : G → ℝ) (n : 0 ≤ t)
    (a : ∀ j, f j ≤ t * L i j) (b : ∀ j, h j ≤ t * L j i) :
    ∑ j, Real.exp (ρ*d i j) * (f j+h j) ≤ t*(B+B) := by
  have col : ∑ j, L j i * Real.exp (ρ*d i j) ≤ B := by
    simpa only [g.symm i] using p.col i
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (p.row i) col) n)
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (a j) (b j)) (Real.exp_nonneg _)).trans_eq (by ring)

theorem Endpoints.value (h : Endpoints N x t D τ U L) (b : Bounds d ρ L B)
    (g : WindowJets.Geometry d) (i : G) :
    ∑ j, Real.exp (ρ*d i j) * (‖U x i j‖ + ‖U x j i‖) ≤ B+B := by
  simpa only [one_mul] using pair_sum b g i (fun j => ‖U x i j‖) (fun j => ‖U x j i‖)
    zero_le_one (fun j => by simpa only [one_mul] using WindowJets.cost (h i j).1.plain)
    (fun j => by simpa only [one_mul] using WindowJets.cost (h i j).2.plain)

theorem cancel_weight {w A C : ℝ} (hw : 0 < w) (k : ℕ)
    (h : A ≤ (D*w)^k*C) : (w^k)⁻¹ * A ≤ D^k*C := by
  rw [inv_mul_le_iff₀ (pow_pos hw _)]
  exact h.trans_eq (by rw [mul_pow]; ring)

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.pair_sum
#print axioms XuGap.ColumnWeights.Endpoints.value
#print axioms XuGap.ColumnWeights.cancel_weight
