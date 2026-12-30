import Regularity.SmoothFiber
import LinkChange

/-!
# The projective fundamental cocycle acts exactly in the adjoint fibers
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


theorem shift_zero (x : Vec) : shiftVec 0 x = x := by
  funext i
  simp [shiftVec]

theorem shift_add (k l : Shift) (x : Vec) :
    shiftVec (k+l) x = shiftVec k (shiftVec l x) := by
  funext i
  simp only [shiftVec,Pi.add_apply,Int.cast_add]
  abel

theorem shift_axis (i : Fin 4) (x : Vec) :
    shiftVec (axisWinding i) x = x + e i := by
  funext j
  simp [axisWinding,shiftVec,e,Pi.single_apply]

theorem wind_add (k l : Shift) : winding (k+l) = winding k + winding l := by
  funext i
  fin_cases i <;> simp [winding,add_comm]

theorem rotation_mul (k l : Shift) (x : Vec) :
    rotation k (shiftVec l x) * rotation l x =
    centralMinus ^ (k 0*l 1) * rotation (k+l) x := by
  simp only [rotation,shift_reflect,Omega_cocycle,wind_add]
  rfl

theorem central_rotate (m : ℤ) (g : U) (v : Fiber) :
    rotate ((centralMinus ^ m * g : U):Mat) v = rotate g v := by
  have t (a : ℤ) : centralMinus ^ (2*a) = 1 := by
    rw [_root_.zpow_mul,show centralMinus^(2:ℤ) = 1 by norm_cast; exact centralMinus_sq,
      _root_.one_zpow]
  have s : m = 2*(m/2) ∨ m = 2*(m/2)+1 := by omega
  rcases s with h | h
  · rw [h,t,one_mul]
  · have q : ((centralMinus * g:U):Mat) = -(g:Mat) := neg_one_mul (g:Mat)
    rw [h,_root_.zpow_add,t,one_mul,_root_.zpow_one,q]
    simp only [rotate,neg_mul,star_neg,mul_neg,neg_neg]

theorem cocycle (k l : Shift) (x : Vec) (v : Fiber) :
    fiberAct (twistRead k (shiftVec l x)) (fiberAct (twistRead l x) v) =
    fiberAct (twistRead (k+l) x) v := by
  rw [←fiber_mul,←physical_rotation,←physical_rotation]
  change rotate ((unitaryLink (_*_):U):Mat) v = rotate ((unitaryLink _:U):Mat) v
  simp only [unitary_product,twistRead,special_unit,rotation_mul,central_rotate]

theorem twist_zero (x : Vec) : twistRead 0 x = 1 := by
  apply link_inj
  rw [twistRead,special_unit]
  change Omega _ _ = unitaryLink 1
  rw [Omega,show theta (winding 0) (reflected x) = 0 by simp [theta,winding],diagonalU_zero]
  exact Units.ext rfl

#print axioms XuGap.MagneticGrid.Regularity.shift_zero
#print axioms XuGap.MagneticGrid.Regularity.shift_add
#print axioms XuGap.MagneticGrid.Regularity.shift_axis
#print axioms XuGap.MagneticGrid.Regularity.wind_add
#print axioms XuGap.MagneticGrid.Regularity.rotation_mul
#print axioms XuGap.MagneticGrid.Regularity.central_rotate
#print axioms XuGap.MagneticGrid.Regularity.cocycle
#print axioms XuGap.MagneticGrid.Regularity.twist_zero

end XuGap.MagneticGrid.Regularity
