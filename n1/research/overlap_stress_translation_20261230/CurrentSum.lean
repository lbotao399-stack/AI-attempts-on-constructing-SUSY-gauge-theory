import StressClaim
import DensityFrame

/-!
# Cancel the two vector improvements before using locality
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace LocalStress
variable {T : Theory}

theorem current_sum (s : Seed T) (a b : Fin 2) :
    T.δb b (T.J 0 a) + T.δ a (T.Jb 0 b) =
      (T.a : ℂ) • ∑ ν, tm ν a b •
        ((2:ℂ) • T.Θ 0 ν + (1/2:ℂ) • T.C3 0 ν) := by
  rw [s.δbJ,s.δJb,← smul_add,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← smul_add]
  congr 1
  module

theorem current_frame (s : Seed T) (a b : Fin 2) :
    T.δb b (T.J 0 a) + T.δ a (T.Jb 0 b) =
      (-2*(T.a : ℂ)) • (∑ ν, pauli ν a b • T.momentumDensity ν) +
      (T.a : ℂ) • (∑ ν, tm ν a b • ((1/2:ℂ) • T.C3 0 ν)) := by
  rw [current_sum s]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [smul_add, smul_add, smul_comm (tm ν a b) (2:ℂ), density_frame]
  module

#print axioms LocalStress.current_sum
#print axioms LocalStress.current_frame
end LocalStress
