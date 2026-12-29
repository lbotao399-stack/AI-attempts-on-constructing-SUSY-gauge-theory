import SpinAnti
import SpinWeights

/-!
# The two antisymmetric chiral Hessians
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace TraceBalance
variable {T : Theory}

theorem split_eps (T : Theory) (X : Fin 2 → Fin 2 → T.L)
    (h : ∀ a b, X a b + X b a = 0) (a b : Fin 2) :
    X a b = eps a b • X 0 1 := by
  have z (i : Fin 2) : X i i = 0 := by
    have y := h i i
    rw [← two_smul ℂ] at y
    exact (smul_eq_zero.mp y).resolve_left (by norm_num)
  have flip : X 1 0 = -X 0 1 := eq_neg_of_add_eq_zero_left (h 1 0)
  fin_cases a <;> fin_cases b
  · change X 0 0 = (0 : ℂ) • _
    rw [z, zero_smul]
  · change X 0 1 = (1 : ℂ) • _
    rw [one_smul]
  · change X 1 0 = (-1 : ℂ) • _
    rw [flip, neg_one_smul]
  · change X 1 1 = (0 : ℂ) • _
    rw [z, zero_smul]

theorem tensor_right (s : Seed T) (d : SpinData T) (a b : Fin 2) :
    (2 : ℂ) • T.δb a (T.lamb b) = -eps a b • T.Fb := by
  have k := split_eps T (fun i j => T.δb i (T.lamb j)) (fun i j => anti_right s d i j T.φb) a b
  rw [k, Fb]
  module

theorem tensor_left (s : Seed T) (d : SpinData T) (a b : Fin 2) :
    (2 : ℂ) • T.δ a (T.lam b) = eps a b • T.F := by
  have k := split_eps T (fun i j => T.δ i (T.lam j)) (fun i j => anti_left s d i j T.φ) a b
  rw [k, F]
  module

#print axioms TraceBalance.split_eps
#print axioms TraceBalance.tensor_right
#print axioms TraceBalance.tensor_left
end TraceBalance
