import XuGap.HookMetric
import D4Bridge.CurrentConserved
import XuGap.StressSystem

/-! Contract the signed Pauli rows of the physical representative, including its trace. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D}
    {V τ : Type*} [AddCommGroup V] [Module ℂ V] (M : PointMultiplet S V τ)

def pauliLinear (V : Type*) [AddCommGroup V] [Module ℂ V] (j : Fin 4) :
    (SpinSlot → V) →ₗ[ℂ] V where
  toFun := pauliRead j
  map_add' a b := by unfold pauliRead; split_ifs <;> simp <;> module
  map_smul' c a := by unfold pauliRead; split_ifs <;> simp <;> module

def currentPartial (j : Fin 4) : V →ₗ[ℂ] V :=
  (pauliLinear V j).comp (LinearMap.pi fun x : SpinSlot => M.deriv x.1 x.2)

theorem currentPartial_apply (j : Fin 4) (v : V) :
    currentPartial M j v = pauliRead j (fun x => M.deriv x.1 x.2 v) := rfl

theorem pauli_trace (U : SpinStress V) :
    (∑ i : Fin 4, (hookSign i : ℂ) • readTwo U i i) =
      (-(1/2) : ℂ) • traceCorrection U := by
  simp [Fin.sum_univ_four,hookSign,readTwo,pauliRead,traceCorrection,smul_smul,
    show (2:Fin 4) ≠ 0 by decide,show (2:Fin 4) ≠ 1 by decide,
    show (3:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 1 by decide,show (3:Fin 4) ≠ 2 by decide,
    smul_add,smul_sub,
    div_mul_eq_mul_div,mul_div_assoc',mul_left_comm Complex.I (2:ℂ)⁻¹,Complex.I_mul_I]
  module

theorem current_row (κ : ℝ) (u : SpinSlot) :
    ∑ i : Fin 4, (hookSign i : ℂ) •
      currentPartial M i (pauliRead i (fzStress M κ u)) = 0 := by
  let B : SpinStress V := fun x y => M.deriv x.1 x.2 (fzStress M κ u y)
  have h := pauli_trace B
  rw [show traceCorrection B = 0 from spin_conservation M κ u,smul_zero] at h
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) h
  rw [currentPartial_apply,readTwo]
  exact congrArg ((hookSign i : ℂ) • ·) (congrArg (pauliRead i) (funext fun x =>
    pauliRead_map (M.deriv x.1 x.2) i (fzStress M κ u)))

theorem current_conservation (κ : ℝ) (j : Fin 4) :
    ∑ i : Fin 4, (hookSign i : ℂ) •
      currentPartial M i (readTwo (fzStress M κ) j i) = 0 := by
  let B (i : Fin 4) (u : SpinSlot) :=
    currentPartial M i (pauliRead i (fzStress M κ u))
  have rows : ∑ i : Fin 4, (hookSign i : ℂ) • B i = 0 := by
    funext u
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,B,current_row]
  have h := congrArg (pauliLinear V j) rows
  rw [map_sum,map_zero] at h
  simp only [map_smul] at h
  simpa only [readTwo,pauliRead_map,pauliLinear,LinearMap.coe_mk,AddHom.coe_mk,B] using h

#print axioms XuGap.NativeSchwartz.pauliLinear
#print axioms XuGap.NativeSchwartz.currentPartial
#print axioms XuGap.NativeSchwartz.currentPartial_apply
#print axioms XuGap.NativeSchwartz.pauli_trace
#print axioms XuGap.NativeSchwartz.current_row
#print axioms XuGap.NativeSchwartz.current_conservation
end XuGap.NativeSchwartz
