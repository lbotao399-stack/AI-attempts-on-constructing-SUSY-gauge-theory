import PhysicalSector.Exponential

/-! Both actual finite partition functions, including the colour seam.
No interchange of limits, positivity or division by either integral. -/
noncomputable section
open MeasureTheory LatticeGap LatticeDag.Energy
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
namespace PhysicalSector

variable {n : ℕ} [NeZero n]

def coefficient (p : Config n → Site n → Fin 4 → Fin 4 → Mat2) (U : Config n) : ℂ :=
  ∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4,
    if μ < ν then (traceReal (p U x μ ν) : ℂ) / 2 else 0

omit [NeZero n] in
theorem coefficient_continuous (p : Config n → Site n → Fin 4 → Fin 4 → Mat2)
    (hp : ∀ x μ ν, Continuous (fun U => p U x μ ν)) : Continuous (coefficient p) := by
  unfold coefficient
  refine continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun μ _ =>
    continuous_finset_sum _ fun ν _ => ?_
  by_cases h : μ < ν
  · simp only [if_pos h]
    exact (Complex.continuous_ofReal.comp (traceReal_continuous.comp (hp x μ ν))).div_const _
  · simp only [if_neg h]
    exact continuous_const

omit [NeZero n] in
theorem weight_split (p : Config n → Site n → Fin 4 → Fin 4 → Mat2) (β : ℂ) (U : Config n) :
    (∏ x : Site n, ∏ μ : Fin 4, ∏ ν : Fin 4,
      if μ < ν then weightC β (p U x μ ν) else 1) =
    Complex.exp (β * coefficient p U) * (∏ x : Site n, ∏ μ : Fin 4, ∏ ν : Fin 4,
      if μ < ν then (collar (p U x μ ν) : ℂ) else 1) := by
  simp only [coefficient, Finset.mul_sum, Complex.exp_sum]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun μ _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ν _ => ?_
  split_ifs
  · rw [weightC, div_mul_eq_mul_div, mul_div_assoc]
  · simp

#print axioms PhysicalSector.coefficient
#print axioms PhysicalSector.coefficient_continuous
#print axioms PhysicalSector.weight_split
end PhysicalSector
