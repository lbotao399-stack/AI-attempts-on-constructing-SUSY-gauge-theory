import ChVClaim
import QlBundle

/-!
# The diagonal spin trace kills time derivatives between opposite chiralities
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace ChiralValues
variable {T : Theory}

theorem diagonal (d : ChargeLift.Data T) (n : T.a ≠ 0)
    {w : T.H} (k : ∀ a (u : T.U.smooth), ⟪w,(T.Qb a u : T.H)⟫_ℂ = 0)
    {v : T.U.smooth} (h : Closed T v) (a : Fin 2) :
    ⟪w,((∑ μ, pauli μ a a • T.U.P μ) v : T.H)⟫_ℂ = 0 := by
  have e := congrArg (fun A : Module.End ℂ T.U.smooth => ⟪w,(A v : T.H)⟫_ℂ) (d.diagonal a)
  simp only [LinearMap.add_apply,Module.End.mul_apply,h a,map_zero,zero_add,
    LinearMap.smul_apply,Submodule.coe_smul,inner_smul_right,k] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr n))

theorem time_zero (d : ChargeLift.Data T) (n : T.a ≠ 0)
    {w : T.H} (k : ∀ a (u : T.U.smooth), ⟪w,(T.Qb a u : T.H)⟫_ℂ = 0)
    {v : T.U.smooth} (h : Closed T v) : ⟪w,(T.U.gen (axis 0) v : T.H)⟫_ℂ = 0 := by
  have t : (∑ μ, pauli μ 0 0 • T.U.P μ) + (∑ μ, pauli μ 1 1 • T.U.P μ) =
      (2 : ℂ) • T.U.P 0 := by
    have z (μ : Fin 4) : pauli μ 0 0 + pauli μ 1 1 = if μ = 0 then 2 else 0 := by
      fin_cases μ <;> norm_num [pauli, Matrix.one_apply]
    rw [← Finset.sum_add_distrib]
    simp_rw [← add_smul,z]
    simp
  have e := congrArg (fun A : Module.End ℂ T.U.smooth => ⟪w,(A v : T.H)⟫_ℂ) t
  simp only [LinearMap.add_apply,Submodule.coe_add,inner_add_right,diagonal d n k h,zero_add,
    LinearMap.smul_apply,Submodule.coe_smul,inner_smul_right] at e
  have u := (mul_eq_zero.mp e.symm).resolve_left (by norm_num)
  rw [PoincareRep.P,LinearMap.smul_apply,if_pos rfl,Submodule.coe_smul,inner_smul_right] at u
  exact (mul_eq_zero.mp u).resolve_left (by simp)

#print axioms ChiralValues.diagonal
#print axioms ChiralValues.time_zero
end ChiralValues
