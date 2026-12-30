import QlFixed

/-!
# Spin trace recovers the time generator on a smooth joint kernel vector
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

theorem null_momentum (d : Data T) (n : T.a ≠ 0) (v : T.U.smooth)
    (h : ∀ a, T.Q a v = 0 ∧ T.Qb a v = 0) : T.U.P 0 v = 0 := by
  have b (a : Fin 2) : (∑ μ, pauli μ a a • T.U.P μ) v = 0 := by
    have e := congrArg (fun A : Module.End ℂ T.U.smooth => A v) (d.diagonal a)
    simp only [LinearMap.add_apply,Module.End.mul_apply,(h a).1,(h a).2,map_zero,
      zero_add,LinearMap.smul_apply] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr n))
  have t : (∑ μ, pauli μ 0 0 • T.U.P μ) + (∑ μ, pauli μ 1 1 • T.U.P μ) =
      (2 : ℂ) • T.U.P 0 := by
    have z (μ : Fin 4) : pauli μ 0 0 + pauli μ 1 1 = if μ = 0 then 2 else 0 := by
      fin_cases μ <;> norm_num [pauli, Matrix.one_apply]
    rw [← Finset.sum_add_distrib]
    simp_rw [← add_smul,z]
    simp
  have e := congrArg (fun A : Module.End ℂ T.U.smooth => A v) t
  simp only [LinearMap.add_apply,b,zero_add,LinearMap.smul_apply] at e
  exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)

#print axioms ChargeLift.null_momentum
end ChargeLift
