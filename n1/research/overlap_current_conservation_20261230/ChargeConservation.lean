import CurrentPair
import AxialDescent
import StressFromCurrent

/-!
# Conservation from trace, chirality and the charge algebra
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace CurrentBalance
variable {T : Theory}

theorem conserved_current (s : Seed T) (d : Data T) (a : Fin 2) :
    ∑ μ, T.der μ (T.J μ a) = 0 := by
  have k := current_pair s a
  rw [axial_descent s d a] at k
  have e : (2 : ℂ) • ∑ μ, T.der μ (T.J μ a) = 0 := by
    rw [k]
    unfold wedge
    module
  exact (smul_eq_zero.mp e).resolve_left (by norm_num)

theorem conserved_stress (s : Seed T) (d : Data T) (ν : Fin 4) :
    ∑ μ, T.der μ (T.Θ μ ν) = 0 :=
  stress_from_div s (conserved_current s d) ν

#print axioms CurrentBalance.conserved_current
#print axioms CurrentBalance.conserved_stress
end CurrentBalance
