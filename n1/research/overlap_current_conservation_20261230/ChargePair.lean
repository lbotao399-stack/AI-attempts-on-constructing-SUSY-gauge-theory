import BalanceDerivative
import DivergencePair

/-!
# Contracting a label variation with the two spinor indices
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace CurrentBalance
variable {T : Theory}

theorem dd_derivation (s : Seed T) (a b c : Fin 2) (V : T.L) :
    T.δ a (T.dd b c V) = T.dd b c (T.δ a V) ∧
    T.δb a (T.dd b c V) = T.dd b c (T.δb a V) := by
  constructor
  · simp only [dd, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      (commuting_charge s _ _ _).1]
  · simp only [dd, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      (commuting_charge s _ _ _).2]

def pair (T : Theory) (X : Fin 2 → Fin 2 → T.L) : T.L :=
  T.dd 0 0 (X 1 1) - T.dd 0 1 (X 1 0) -
  T.dd 1 0 (X 0 1) + T.dd 1 1 (X 0 0)

theorem axial_pair (s : Seed T) (a : Fin 2) :
    pair T (fun b c => T.δ a (T.bi T.R b c)) = (2 : ℂ) • T.δ a T.divR := by
  have k := congrArg (T.δ a) (contract T T.R)
  simpa only [pair, map_add, map_sub, map_smul, divR, (dd_derivation s _ _ _ _).1] using k

def wedge (T : Theory) (a : Fin 2) := T.dd a 0 (T.lamb 1) - T.dd a 1 (T.lamb 0)

theorem correction (T : Theory) (a : Fin 2) :
    pair T (fun b c => (4 * T.r / 3 * eps a b) • T.lamb c) =
      (4 * T.r / 3) • wedge T a := by
  fin_cases a <;> simp [pair, eps, wedge, map_smul, smul_sub]
  module

#print axioms CurrentBalance.dd_derivation
#print axioms CurrentBalance.pair
#print axioms CurrentBalance.axial_pair
#print axioms CurrentBalance.wedge
#print axioms CurrentBalance.correction
end CurrentBalance
