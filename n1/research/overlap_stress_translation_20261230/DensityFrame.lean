import StressClaim
import Components

/-!
# Convert the four stress components to the original real-time frame
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace LocalStress
variable {T : Theory}

theorem pauli_injective {M : Type} [AddCommGroup M] [Module ℂ M]
    {X : Fin 4 → M} (h : ∀ a b : Fin 2, ∑ μ, pauli μ a b • X μ = 0) :
    ∀ μ, X μ = 0 := by
  have u := h 0 0
  have v := h 1 1
  have w := h 0 1
  have z := h 1 0
  simp [pauli,Fin.sum_univ_four] at u v w z
  have l := pair_zero u v
  have k := pair_zero z w
  intro μ
  fin_cases μ
  · exact l.1
  · exact k.1
  · exact (smul_eq_zero.mp k.2).resolve_left Complex.I_ne_zero
  · exact l.2

theorem density_frame (T : Theory) (a b : Fin 2) (ν : Fin 4) :
    tm ν a b • T.Θ 0 ν = -(pauli ν a b • T.momentumDensity ν) := by
  unfold Theory.momentumDensity tm
  by_cases e : ν = 0
  · simp [e,pauli]
  · simp only [e,if_false, Matrix.smul_apply, smul_eq_mul, smul_smul]
    rw [_root_.neg_mul, neg_smul, mul_comm]

#print axioms LocalStress.pauli_injective
#print axioms LocalStress.density_frame
end LocalStress
