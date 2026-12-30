import Regularity.TrialMaps

/-!
# Spin matrices commute with coordinates and partial derivatives
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open Finset


theorem spin_square (i : Fin 4) : spinOp i * spinOp i = 1 :=
  op_ext fun u x => involution i (u.val x)

theorem spin_swap {i j : Fin 4} (h : i ≠ j) :
    spinOp i * spinOp j = -(spinOp j * spinOp i) :=
  op_ext fun u x => anticommutation i j h (u.val x)

theorem spin_rel (i j : Fin 4) :
    spinOp i * spinOp j + spinOp j * spinOp i = if i=j then 1+1 else 0 := by
  by_cases h : i = j
  · subst j
    rw [spin_square,if_pos rfl]
  rw [spin_swap h,if_neg h]
  exact _root_.neg_add_cancel (spinOp j * spinOp i)

theorem spin_times (i : Fin 4) {f : Vec → ℝ} (p : ContDiff ℝ ∞ f) :
    Commute (spinOp i) (timesOp f p) :=
  op_ext fun u x => (gammaReal i).map_smul (f x) (u.val x)

theorem spin_coord (a : Vec) (i j : Fin 4) : Commute (spinOp i) (xOp a j) :=
  spin_times _ _

theorem spin_grad (i j : Fin 4) : Commute (spinOp i) (gradOp j) := by
  apply op_ext
  intro u x
  change gammaReal i (fderiv ℝ u.val x (e j)) =
    fderiv ℝ (gammaReal i ∘ u.val) x (e j)
  rw [((gammaReal i).hasFDerivAt.comp x (u.diff x).hasFDerivAt).fderiv]
  rfl

def flatOp : Operator := ∑ i, spinOp i * gradOp i

def radialOp (a : Vec) : Operator := ∑ i, spinOp i * xOp a i

def eulerOp (a : Vec) : Operator := ∑ i, xOp a i * gradOp i

def shiftEuler (a : Vec) : Operator := eulerOp a + (1 + 1)

def angular (a : Vec) : Operator := radialOp a * flatOp - shiftEuler a

#print axioms XuGap.MagneticGrid.Regularity.spin_square
#print axioms XuGap.MagneticGrid.Regularity.spin_swap
#print axioms XuGap.MagneticGrid.Regularity.spin_rel
#print axioms XuGap.MagneticGrid.Regularity.spin_times
#print axioms XuGap.MagneticGrid.Regularity.spin_coord
#print axioms XuGap.MagneticGrid.Regularity.spin_grad
#print axioms XuGap.MagneticGrid.Regularity.flatOp
#print axioms XuGap.MagneticGrid.Regularity.radialOp
#print axioms XuGap.MagneticGrid.Regularity.eulerOp
#print axioms XuGap.MagneticGrid.Regularity.shiftEuler
#print axioms XuGap.MagneticGrid.Regularity.angular

end XuGap.MagneticGrid.Regularity
