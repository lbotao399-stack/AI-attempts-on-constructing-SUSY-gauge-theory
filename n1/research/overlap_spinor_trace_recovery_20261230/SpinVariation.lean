import SpinClaim
import SpinWeights

/-!
# Contracting both mixed variations before traces
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex
open GoT GoT.Theory LocalStress
namespace TraceBalance
variable {T : Theory}

theorem read_row (s : Seed T) (a b : Fin 2) :
    T.δb a (T.bi (fun μ => T.J μ 0) 1 b - T.bi (fun μ => T.J μ 1) 0 b) =
      (T.a : ℂ) • test T (row a b) (up T) := by
  simp only [bi, test, map_sum, map_sub, map_smul, s.δbJ, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  simp only [up, row]
  module

theorem read_col (s : Seed T) (a b : Fin 2) :
    T.δ a (T.bi (fun μ => T.Jb μ 0) b 1 - T.bi (fun μ => T.Jb μ 1) b 0) =
      (T.a : ℂ) • test T (col a b) (down T) := by
  simp only [bi, test, map_sum, map_sub, map_smul, s.δJb, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  simp only [down, col]
  module

#print axioms TraceBalance.read_row
#print axioms TraceBalance.read_col
end TraceBalance
