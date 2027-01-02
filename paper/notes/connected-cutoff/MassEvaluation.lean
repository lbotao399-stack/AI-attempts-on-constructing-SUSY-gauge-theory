import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! # Integrability of the mass polynomial coefficients

The same interpolation nodes work on the entire conull set of polynomials
of bounded degree. Measurability of a polynomial-valued choice is unnecessary.
-/
namespace Paper.Occupied
open MeasureTheory Polynomial

theorem mass_coeff_integrable {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (P : α → Polynomial ℝ) {D : ℕ}
    (hd : ∀ᵐ x ∂μ, (P x).natDegree ≤ D)
    (hi : ∀ t : ℝ, Integrable (fun x => (P x).eval t) μ) (j : ℕ) :
    Integrable (fun x => (P x).coeff j) μ := by
  let s := Finset.range (D+1)
  let v : ℕ → ℝ := fun i => i
  have hv : Set.InjOn v s := Nat.cast_injective.injOn
  have hsum : Integrable (fun x => ∑ i ∈ s,
      (P x).eval (v i) * (Lagrange.basis s v i).coeff j) μ := by
    exact integrable_finsetSum s fun i _ => (hi (v i)).mul_const _
  refine hsum.congr ?_
  filter_upwards [hd] with x hx
  have hdeg : (P x).degree < s.card := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [Nat.cast_withBot,Nat.cast_withBot,WithBot.coe_lt_coe]
    simpa only [s,Finset.card_range] using Nat.lt_succ_of_le hx
  have he := congrArg (fun q : Polynomial ℝ => q.coeff j) (Lagrange.eq_interpolate hv hdeg)
  simpa only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul] using he.symm

end Paper.Occupied
#print axioms Paper.Occupied.mass_coeff_integrable
