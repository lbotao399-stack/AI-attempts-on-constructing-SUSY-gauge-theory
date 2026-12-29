import GoT.Defs

/-!
# Recover a four-vector from its four spinor components
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace LocalStress
variable {T : Theory}

variable {M : Type} [AddCommGroup M] [Module ℂ M]

theorem pair_zero {x y : M} (u : x + y = 0) (v : x + -y = 0) : x = 0 ∧ y = 0 := by
  have z := add_left_cancel (u.trans v.symm)
  have b : (2:ℂ) • y = 0 := by rw [two_smul]; exact (congrArg (fun b => b + y) z).trans (neg_add_cancel _)
  have hy := (smul_eq_zero.mp b).resolve_left (by norm_num)
  exact ⟨by simpa [hy] using u,hy⟩

theorem components {X : Fin 4 → M} (h : ∀ a b : Fin 2, ∑ μ, tm μ a b • X μ = 0) :
    ∀ μ, X μ = 0 := by
  have u := h 0 0
  have v := h 1 1
  have w := h 0 1
  have z := h 1 0
  simp [tm,pauli,Fin.sum_univ_four] at u v w z
  have l := pair_zero v u
  have k := pair_zero z w
  intro μ
  fin_cases μ
  · exact l.1
  · exact (smul_eq_zero.mp (neg_eq_zero.mp k.1)).resolve_left Complex.I_ne_zero
  · exact k.2
  · exact (smul_eq_zero.mp l.2).resolve_left Complex.I_ne_zero

#print axioms LocalStress.pair_zero
#print axioms LocalStress.components
end LocalStress
