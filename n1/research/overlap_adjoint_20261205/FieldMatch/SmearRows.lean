import SpinRows
import LocalBounds.FrameCoordinates

/-!
# The smeared current, the one-form and their mixed primitive

The fixed scalar coefficient is the one in the original FZ multiplet.
The same dotted vector occurs in the variation and the null current.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4900

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D} (M : PointMultiplet S V τ)

theorem current_smear (f : τ) (z : Z) (i : Fin 2) (y : Z) :
    M.smear f true (M.polarA (components z) i (components y)) =
      rowField (M.fz f) z i y := by
  simp only [PointMultiplet.polarA,HookFrame.q,HookFrame.j,PointMultiplet.rightHook,spinEval,
    LinearMap.add_apply,LinearMap.smul_apply,map_smul,map_add,M.hbar,M.hJ,
    Bool.not_true,Bool.false_eq_true,if_false]
  rw [rowField,FZ.c₁,M.common,spinCurrent,map_add,map_smul,map_smul]
  rfl

theorem ray_smear (f : τ) (z : Z) :
    M.smear f true (M.rayCurrent (components (bar z))) = nullField (M.fz f) z := by
  rw [null_rows,spinEval,map_add,map_smul,map_smul,current_smear,current_smear]
  rfl

theorem velocity_smear (f : τ) (w : Momentum) (z : Z) :
    M.smear f true (M.oneForm w (components z)) =
      rowField (M.fz f) z 0 (firstRow (coordinates w)) +
      rowField (M.fz f) z 1 (secondRow (coordinates w)) := by
  rw [offset_rows,map_add,current_smear,current_smear]
  rfl

theorem mixed_smear (f : τ) (z : Z) (i : Fin 2) :
    M.smear f false (spinEval (components (bar z))
      (fun k => M.mixedAt (components z) i k)) =
      (1/2:ℂ) • S.undotted i true (nullField (M.fz f) z) -
        (M.fz f).c₁ • nullDerivative S z (spinCurrent (M.fz f) i z) := by
  have x (k : Fin 2) :
      M.smear f false (M.rightHook.p k (components z) (M.rightHook.j i (components z))) =
        spinDerivative S k z (spinCurrent (M.fz f) i z) := by
    simp only [PointMultiplet.rightHook,HookFrame.p,HookFrame.j,spinEval,
      LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,M.hd,M.hJ,
      Bool.false_eq_true,if_false]
    rw [spinCurrent,map_add,map_smul,map_smul]
    rfl
  simp only [spinEval,PointMultiplet.mixedAt,map_sub,map_add,map_smul,x,M.hQ,
    Bool.not_false,current_smear,nullField,nullDerivative,FZ.c₁,M.common,
    LinearMap.add_apply,LinearMap.smul_apply]
  simp [components,bar,map_smul,map_add]
  module

#print axioms XuGap.EnergyUnits.current_smear
#print axioms XuGap.EnergyUnits.ray_smear
#print axioms XuGap.EnergyUnits.velocity_smear
#print axioms XuGap.EnergyUnits.mixed_smear
end EnergyUnits
end XuGap
