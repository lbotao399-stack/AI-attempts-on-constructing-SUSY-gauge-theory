import ChargeLimit.WardContact

/-! Periodic summation by parts at the exact finite regulator.
A profile may cross the chosen representatives of the torus. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.LatticeWard
open ChargeLimit.Finite Contact
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : MatrixZ} {k : ℕ}
variable {O A B : Observable N} {x : Fin k → Lattice N} {l : Fin k → Paper.Field}

def drop (f : Lattice N → ℂ) (μ : Fin 4) (p : Lattice N) :=
  f p - f (p + unitStep μ)

theorem summation (f v : Lattice N → ℂ) (μ : Fin 4) :
    (∑ p, f p * (v p - v (p - unitStep μ))) =
      ∑ p, drop f μ p * v p := by
  simp only [drop,mul_sub,sub_mul,Finset.sum_sub_distrib]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight (unitStep μ : Lattice N))
    (fun p => f p * v (p - unitStep μ))]
  simp

theorem difference (f : Lattice N → ℂ) (v : Lattice N → Fin 4 → ℂ) :
    (∑ p, f p * ∑ μ, (v p μ - v (p - unitStep μ) μ)) =
      ∑ μ, ∑ p, drop f μ p * v p μ := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ => summation f (fun p => v p μ) μ

end ChargeLimit.LatticeWard
