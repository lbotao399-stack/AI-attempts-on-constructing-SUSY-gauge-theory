import TargetThinAnnihilator.Counting

/-! Integrate each ordered raw probe once. The upper bound concerns integrals of the individual absolute values, without a joint supremum. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
omit [Fintype n] in
theorem integrate_tariff (v : Ω → List n → ℝ) (s : Finset n) (P : List n) (k : ℕ)
    (hv : ∀ l, orders s k l → Integrable (fun u => v u (P ++ l)) μ) :
    Integrable (fun u => tariff (v u) s P k) μ ∧
    (∫ u, tariff (v u) s P k ∂μ) =
      tariff (fun l => ∫ u, v u l ∂μ) s P k := by
  induction k generalizing s P with
  | zero =>
    have hh := hv [] (by simp [orders])
    simpa only [tariff, List.append_nil, eq_self, and_true] using hh
  | succ k ih =>
    have all (i : n) (hi : i ∈ s) (j : n) (hj : j ∈ s.erase i) :=
      ih ((s.erase i).erase j) (P ++ [i,j]) (fun l hl => by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          hv (i::j::l) (prepend hi hj hl))
    have inner (i : n) (hi : i ∈ s) :=
      integrable_finsetSum (s.erase i) (fun j hj => (all i hi j hj).1)
    simp only [tariff]
    refine ⟨integrable_finsetSum s inner, ?_⟩
    rw [integral_finsetSum s inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum (s.erase i) (fun j hj => (all i hi j hj).1)]
    exact Finset.sum_congr rfl fun j hj => (all i hi j hj).2

omit [Fintype n] in
theorem integral_tariff_le (v : Ω → List n → ℝ) (s : Finset n) (P : List n) (k : ℕ)
    {B : ℝ} (hv : ∀ l, orders s k l →
      Integrable (fun u => v u (P ++ l)) μ ∧ (∫ u, v u (P ++ l) ∂μ) ≤ B) :
    (∫ u, tariff (v u) s P k ∂μ) ≤ (s.card.descFactorial (2*k) : ℝ) * B := by
  rw [(integrate_tariff v s P k fun l hl => (hv l hl).1).2]
  exact tariff_bound s P k fun l hl => (hv l hl).2

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.integrate_tariff
#print axioms TargetThinAnnihilator.integral_tariff_le
