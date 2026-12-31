import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Complex.Basic

/-! The real-form polynomial receiver for free on-shell plane waves.
This proves algebraically that evaluation on conjugate spinor pairs detects
all complex polynomials in independent dotted and undotted spinors. It does not
construct the field-reference map or a free Fock space. -/
noncomputable section
open MvPolynomial
open scoped ComplexConjugate
set_option linter.unnecessarySeqFocus false
namespace FreeRealForm

/-- A complex polynomial vanishing whenever every variable is real is zero. -/
theorem real_form_zero {ι : Type*} (P : MvPolynomial ι ℂ)
    (h : ∀ a : ι → ℝ, P.eval (fun i => (a i : ℂ)) = 0) : P = 0 := by
  classical
  letI : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  apply MvPolynomial.funext_set (fun _ => Set.range ((↑) : ℝ → ℂ))
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
  intro x hx
  choose a ha using fun i => hx i (Set.mem_univ i)
  have ex : x = fun i => (a i : ℂ) := funext fun i => (ha i).symm
  have hz : P.eval x = 0 := ex ▸ h a
  simpa using hz

/-- The complex-linear chart (a,b) ↦ (a+ib,a−ib), a chart on independent pairs. -/
def chart {ι : Type*} (a : ι ⊕ ι → ℂ) : ι ⊕ ι → ℂ :=
  Sum.elim (fun i => a (.inl i) + Complex.I*a (.inr i))
    (fun i => a (.inl i) - Complex.I*a (.inr i))

def chartPoly {ι : Type*} : ι ⊕ ι → MvPolynomial (ι ⊕ ι) ℂ :=
  Sum.elim (fun i => X (.inl i) + C Complex.I*X (.inr i))
    (fun i => X (.inl i) - C Complex.I*X (.inr i))

/-- The polynomial substitution represents this chart exactly. -/
theorem eval_chart {ι : Type*} (P : MvPolynomial (ι ⊕ ι) ℂ)
    (a : ι ⊕ ι → ℂ) : (aeval chartPoly P).eval a = P.eval (chart a) := by
  have h : (aeval a : MvPolynomial (ι ⊕ ι) ℂ →ₐ[ℂ] ℂ).comp (aeval chartPoly) =
      aeval (chart a) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i <;> simp [chartPoly, chart]
  exact DFunLike.congr_fun h P

/-- The real chart lands on the conjugate-pair locus. -/
theorem chart_real {ι : Type*} (a : ι ⊕ ι → ℝ) :
    ∃ z : ι → ℂ, chart (fun i => (a i : ℂ)) = Sum.elim z (fun i => conj (z i)) := by
  refine ⟨fun i => (a (.inl i) : ℂ) + Complex.I*(a (.inr i) : ℂ), ?_⟩
  funext i
  cases i <;> simp [chart, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]

/-- The same chart over complex coordinates is surjective. -/
theorem chart_surjective {ι : Type*} : Function.Surjective (@chart ι) := by
  intro x
  refine ⟨Sum.elim (fun i => (x (.inl i) + x (.inr i))/2)
      (fun i => (-Complex.I) * ((x (.inl i) - x (.inr i))/2)), ?_⟩
  funext i
  have hI : Complex.I * (-Complex.I) = 1 := by
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  cases i with
  | inl i =>
    simp only [chart, Sum.elim_inl, Sum.elim_inr]
    rw [← mul_assoc, hI, one_mul, ← add_div]
    rw [sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero, add_self_div_two]
  | inr i =>
    simp only [chart, Sum.elim_inl, Sum.elim_inr]
    rw [← mul_assoc, hI, one_mul, ← sub_div]
    rw [sub_eq_add_neg (x (.inl i) + x (.inr i)), neg_sub]
    rw [add_comm (x (.inl i)) (x (.inr i)), sub_eq_add_neg, add_add_add_comm, add_neg_cancel,
      add_zero, add_self_div_two]

/-- Positive-energy real null plane waves are algebraically detecting in the
spinor variables: conjugate spinor assignments detect polynomials in the two
independent complex spinors, including arbitrarily many labeled legs. -/
theorem conjugate_pairs_zero {ι : Type*} (P : MvPolynomial (ι ⊕ ι) ℂ)
    (h : ∀ z : ι → ℂ, P.eval (Sum.elim z (fun i => conj (z i))) = 0) : P = 0 := by
  let Q : MvPolynomial (ι ⊕ ι) ℂ := aeval chartPoly P
  have hQ : Q = 0 := by
    apply real_form_zero
    intro a
    obtain ⟨z, hz⟩ := chart_real a
    change (aeval chartPoly P).eval _ = 0
    rw [eval_chart, hz, h]
  letI : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  apply MvPolynomial.funext
  intro x
  obtain ⟨a, rfl⟩ := chart_surjective x
  rw [← eval_chart]
  change Q.eval a = (0 : MvPolynomial (ι ⊕ ι) ℂ).eval (chart a)
  rw [hQ]
  simp

end FreeRealForm
#print axioms FreeRealForm.real_form_zero
#print axioms FreeRealForm.eval_chart
#print axioms FreeRealForm.chart_real
#print axioms FreeRealForm.chart_surjective
#print axioms FreeRealForm.conjugate_pairs_zero
