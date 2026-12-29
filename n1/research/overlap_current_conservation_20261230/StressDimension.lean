import CurrentDimension
import ImprovementDimension

/-!
# The improved stress tensor lies at level eight
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace CurrentBalance
variable {T : Theory}

theorem stress_dim (s : Seed T) (d : Data T) (μ ν : Fin 4) :
    T.Θ μ ν ∈ T.dim 8 := by
  let B (i : Fin 4) := T.Θ μ i + (1/2 : ℂ) • T.C1 μ i + (1/4 : ℂ) • T.C3 μ i
  have mem (a b : Fin 2) : ∑ i, tm i a b • B i ∈ T.dim 8 := by
    have a0 : (T.a : ℂ) ≠ 0 := ofReal_ne_zero.mpr s.a_pos.ne'
    have m := (d.δ_dim b 7 _ (current_dim s d μ a).1).2
    rw [s.δbJ b μ a] at m
    have v := (T.dim 8).smul_mem (T.a : ℂ)⁻¹ m
    rw [inv_smul_smul₀ a0] at v
    exact v
  have r := recover (T.dim 8) B mem ν
  unfold B at r
  have y := (T.dim 8).sub_mem r ((T.dim 8).smul_mem (1/4 : ℂ) (third_dim d μ ν))
  rw [add_sub_cancel_right] at y
  have z := (T.dim 8).sub_mem y ((T.dim 8).smul_mem (1/2 : ℂ) (first_dim d μ ν))
  rwa [add_sub_cancel_right] at z

#print axioms CurrentBalance.stress_dim
end CurrentBalance
