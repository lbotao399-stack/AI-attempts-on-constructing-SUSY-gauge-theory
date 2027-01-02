import MassSpectrum

/-! # Spectral factorization and degree of the gluino mass polynomial

The fourth power has one factor of degree at most two per component.
A unit eigenvalue gives a constant factor, so the bound allows a degree drop.
-/
namespace Paper.Occupied
open Polynomial
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N) (h : Regular U)
variable {P : Polynomial ℝ} (hp : ∀ m : ℝ, P.eval m = (gluinoIntegral cut U m 0).re)
include h hp

theorem mass_polynomial_spectrum :
    ∃ d : Component N → ℝ, (∀ i, 0 ≤ d i) ∧ (∀ i, d i ≤ 1) ∧
      P^4 = ∏ i, (C (d i) + C (1-d i)*X^2) := by
  obtain ⟨d,h0,h1,e⟩ := mass_spectrum cut U h
  refine ⟨d,h0,h1,Polynomial.funext fun m => ?_⟩
  simp only [eval_pow,hp,e,eval_prod,eval_add,eval_C,eval_mul,eval_X]

theorem mass_degree : P.natDegree ≤ 6 * (N:ℕ)^4 := by
  obtain ⟨d,_,_,e⟩ := mass_polynomial_spectrum cut U h hp
  have hb : 4 * P.natDegree ≤ 4 * (6 * (N:ℕ)^4) := by
    calc
      _ = (P^4).natDegree := (natDegree_pow P 4).symm
      _ = (∏ i, (C (d i) + C (1-d i)*X^2)).natDegree := congrArg natDegree e
      _ ≤ ∑ i : Component N, (C (d i) + C (1-d i)*X^2).natDegree :=
        natDegree_prod_le _ _
      _ ≤ ∑ _i : Component N, (2:ℕ) := by
        refine Finset.sum_le_sum fun i _ => natDegree_add_le_of_degree_le ?_
          ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 2))
        simp
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,
          Component,Lattice,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
        ring
  omega

end Paper.Occupied
