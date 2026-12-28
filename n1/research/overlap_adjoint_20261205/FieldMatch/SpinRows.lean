import LocalBounds.Gradient
import XuGap.QuarticPower
import XuGap.DottedColumns

/-!
# The same two Pauli rows in the two point-field calculations

The dotted frame is the input of the real smear calculation. The first
argument of the strict null current is its undotted conjugate.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open UniformGradient

set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4600

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D}

theorem columns_bar (z : Z) : conj (components (bar z)) = components z := by
  funext i
  fin_cases i <;> simp [components,bar]

theorem columns_perp (z : Z) : spinPartner (components z) = components (perp z) := by
  funext i
  fin_cases i <;> simp [spinPartner,components,perp]

theorem pauli_rows (A : SpinSlot → V) (w : Momentum) :
    directionRead w A =
      spinEval (components (((w 0 : ℂ) + w 3)/2, ((w 1 : ℂ) + Complex.I * (w 2 : ℂ))/2))
        (fun j => A (0,j)) +
      spinEval (components (((w 1 : ℂ) - Complex.I * (w 2 : ℂ))/2, ((w 0 : ℂ) - w 3)/2))
        (fun j => A (1,j)) := by
  have h (x : Fin 4 → ℂ) :
      (∑ j, x j • pauliRead j A) =
        spinEval (components ((x 0 + x 3)/2, (x 1 + Complex.I * x 2)/2)) (fun j => A (0,j)) +
        spinEval (components ((x 1 - Complex.I * x 2)/2, (x 0 - x 3)/2)) (fun j => A (1,j)) := by
    simp [Fin.sum_univ_four,pauliRead,spinEval,components]
    module
  exact h (fun i => (w i : ℂ))

variable (M : PointMultiplet S V τ)

theorem null_rows (z : Z) :
    M.rayCurrent (components (bar z)) =
      spinEval (components (bar z)) (fun i => M.polarA (components z) i (components z)) := by
  rw [PointMultiplet.rayCurrent,onRay,columns_bar]
  have h (x : WeylPair) (A : SpinForm V) (y : WeylPair) :
      A x y y = spinEval x (fun i => A (spinUnit i) y y) := by
    conv_lhs => rw [← spinUnit_expansion x]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,spinEval]
  rw [h]
  simp only [spinEval,HookFrame.currentForm_diag,PointMultiplet.polarA]
  module

theorem offset_rows (w : Momentum) (z : Z) :
    M.oneForm w (components z) =
      M.polarA (components z) 0
        (components (((w 0 : ℂ) + w 3)/2, ((w 1 : ℂ) + Complex.I * (w 2 : ℂ))/2)) +
      M.polarA (components z) 1
        (components (((w 1 : ℂ) - Complex.I * (w 2 : ℂ))/2, ((w 0 : ℂ) - w 3)/2)) := by
  change spinEval (components z) (fun i => (-1/(2*M.cX)) • M.bar i
    (directionRead w (fun j => M.J j.1 j.2))) = _
  rw [pauli_rows]
  simp only [PointMultiplet.polarA,HookFrame.q,HookFrame.j,PointMultiplet.rightHook,
    spinEval,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
  module

theorem primitive_columns (w : Momentum) (z p : Z) (B : V) :
    M.movingPrimitive w (components (bar z)) (components p) B =
      directionRead w (fun i => spinEval (components (bar z)) (fun k =>
        M.curlPart (components z) (components p) B i.1 k (spinUnit i.2))) := by
  rw [PointMultiplet.movingPrimitive,columns_bar]
  simp only [spinEval,directionRead,Fin.sum_univ_four,pauliRead]
  simp only [show (0 : Fin 4) ≠ 1 by decide,show (1 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 0 by decide,show (2 : Fin 4) ≠ 1 by decide,
    show (3 : Fin 4) ≠ 0 by decide,show (3 : Fin 4) ≠ 1 by decide,
    show (3 : Fin 4) ≠ 2 by decide,ite_true,ite_false]
  module

#print axioms XuGap.EnergyUnits.columns_bar
#print axioms XuGap.EnergyUnits.columns_perp
#print axioms XuGap.EnergyUnits.pauli_rows
#print axioms XuGap.EnergyUnits.null_rows
#print axioms XuGap.EnergyUnits.offset_rows
#print axioms XuGap.EnergyUnits.primitive_columns
end EnergyUnits
end XuGap
