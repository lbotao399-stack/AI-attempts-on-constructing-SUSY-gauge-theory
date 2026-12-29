import CurrentPair
import SpinAnti

/-!
# Dotted contraction and the sign of the improvement
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace TraceBalance
variable {T : Theory}

open CurrentBalance

theorem pair_mirror (s : Seed T) (a : Fin 2) :
    (2 : ℂ) • ∑ μ, T.der μ (T.Jb μ a) =
      -(2 : ℂ) • T.δb a T.divR - (4 * T.rb / 3) •
        (T.dd 0 a (T.lam 1) - T.dd 1 a (T.lam 0)) := by
  have h := congrArg (T.δb a) (contract T T.R)
  simp only [map_add, map_sub, map_smul, (dd_derivation s _ _ _ _).2,
    s.δbR, map_neg] at h
  rw [← contract T (fun μ => T.Jb μ a), neg_smul, divR, ← h]
  fin_cases a <;> simp [epsd, eps, smul_sub] <;> module

#print axioms TraceBalance.pair_mirror
end TraceBalance
