import TwistedVacuum.Sample

/-! Exact residual recursion for arbitrary probability measures. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {K : X → X → ℝ} {n : ℕ}


theorem eliminate (hs : ∀ x y, K x y = K y x)
    (hd : Integrable (fun x => K x x) μ) (hr : ∀ x, Integrable (K x) μ)
    (hm : Integrable (row μ K) μ) (m : ℕ) (x : Fin n → X) :
    (∫ y, residual μ K m (Fin.cons y x) ∂μ) = residual μ K (m + 1) x := by
  let A (y : X) := ∑ i, K (x i) y
  have hA : Integrable A μ := integrable_finset_sum _ fun i _ => hr (x i)
  have eA : ∫ y, A y ∂μ = ∑ i, row μ K (x i) :=
    integral_finset_sum _ fun i _ => hr (x i)
  let c := 2 * (m : ℝ) * ∑ i, row μ K (x i) + energy K x +
    (m : ℝ) * diag μ K + (m : ℝ) * (m - 1 : ℝ) * total μ K
  have e (y : X) : residual μ K m (Fin.cons y x) =
      K y y + 2 * A y + 2 * (m : ℝ) * row μ K y + c := by
    unfold residual A c
    rw [energy_cons hs,Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring
  simp_rw [e]
  have h₁ : Integrable (fun y => K y y + 2 * A y) μ := hd.add (hA.const_mul _)
  have h₂ : Integrable (fun y => K y y + 2 * A y + 2 * (m : ℝ) * row μ K y) μ :=
    h₁.add (hm.const_mul _)
  rw [integral_add h₂ (integrable_const _), integral_add h₁ (hm.const_mul _),
    integral_add hd (hA.const_mul _),
    integral_const_mul, integral_const_mul, eA, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  unfold residual c diag total
  push_cast
  ring

#print axioms TwistedVacuum.eliminate

end TwistedVacuum
end
