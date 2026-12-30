import VaPoly

/-!
# Boundedness on the Lorentz real form forces a constant polynomial restriction
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorValue
variable {T : Theory}

open GoT.RealFormDense

theorem bounded_entries (p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ) {C : ℝ}
    (h : ∀ A B : SL2, B.1 = A.1.map conj → ‖p.eval (entries A B)‖ ≤ C)
    (A B : SL2) : p.eval (entries A B) = (pull p).eval 0 := by
  have k : pull p = MvPolynomial.C ((pull p).eval 0) := by
    refine bounded_pull _ (C := C) ?_
    intro v
    rw [eval_pull]
    apply h
    rw [← elem_conj]
    congr 2
    funext i
    simp
  obtain ⟨a,rfl⟩ := elem_surj A
  obtain ⟨b,rfl⟩ := elem_surj B
  let v := fun i : Bool × Fin 4 =>
    if i.1 then (a i.2 + b i.2) / 2 else (a i.2 - b i.2) / (2 * Complex.I)
  have ea : (fun i => v (true,i) + Complex.I * v (false,i)) = a := by
    funext i
    simp only [v,if_true,Bool.false_eq_true,if_false]
    field_simp
    ring
  have eb : (fun i => v (true,i) + -Complex.I * v (false,i)) = b := by
    funext i
    simp only [v,if_true,Bool.false_eq_true,if_false]
    field_simp
    ring
  have m := eval_pull p v
  rw [ea,eb] at m
  exact m.symm.trans (by conv_lhs => rw [k,MvPolynomial.eval_C])

#print axioms SectorValue.bounded_entries
end SectorValue
