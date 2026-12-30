import TwistedVacuum.Positive

/-! Entrywise convergence and the exponential, with no bound on the coupling. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open scoped ComplexConjugate
variable {ι : Type} [Fintype ι] {A B : ι → ι → ℝ}


theorem tendsto_form (c : ι → ℝ) {K : ℕ → ι → ι → ℝ}
    (h : ∀ i j, Tendsto (fun n => K n i j) atTop (𝓝 (A i j))) :
    Tendsto (fun n => form (K n) c) atTop (𝓝 (form A c)) := by
  unfold form
  exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
    tendsto_const_nhds.mul (h i j)

theorem multiplier_limit {K : ℕ → ι → ι → ℝ} (hK : ∀ n, Multiplier (K n))
    (h : ∀ i j, Tendsto (fun n => K n i j) atTop (𝓝 (A i j))) : Multiplier A := by
  intro C hc c
  apply ge_of_tendsto (tendsto_form c (K := fun n i j => K n i j * C i j)
      fun i j => (h i j).mul tendsto_const_nhds)
  exact Eventually.of_forall fun n => hK n _ hc c

theorem Multiplier.exp (h : Multiplier A) : Multiplier fun i j => Real.exp (A i j) := by
  let seq (k : ℕ) (i j : ι) : ℝ := A i j ^ k / k.factorial
  have p (k : ℕ) : Multiplier (seq k) := by
    unfold seq
    simp only [div_eq_mul_inv]
    exact (h.pow k).mul (constant (by positivity))
  apply multiplier_limit (K := fun n i j => ∑ k ∈ Finset.range n, seq k i j)
    (fun n => multiplier_sum _ seq fun k _ => p k)
  intro i j
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (NormedSpace.expSeries_div_summable ℝ (A i j)).hasSum.tendsto_sum_nat

theorem Multiplier.scale (h : Multiplier A) {r : ℝ} (hr : 0 ≤ r) :
    Multiplier (fun i j => r * A i j) :=
  (constant hr).mul h

#print axioms TwistedVacuum.tendsto_form
#print axioms TwistedVacuum.multiplier_limit
#print axioms TwistedVacuum.Multiplier.exp
#print axioms TwistedVacuum.Multiplier.scale

end TwistedVacuum
end
