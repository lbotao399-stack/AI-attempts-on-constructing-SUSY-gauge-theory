import RegularFlux
import NativeSquare

/-!
# The exact reflected adjoint cocycle on every translate of the unit cell
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff FourierTransform BigOperators ComplexConjugate
open MeasureTheory Topology Filter
open XuGap.NativePTransitions947 (Vec Shift shiftVec)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

variable {ε : ℝ} {u f g : Vec → Fiber}
open Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 (Mat diagonalRotation)
open XuGap.NativeMagneticNeutralLift947 (perturbPhi)
open XuGap.NativeMagneticSmoothPerturb947 (perturbPhi_contDiff_nat)
open XuGap.ActualFiniteSU2OverlapU01 (colorBasis)
open XuGap.NativePTransitions947 (U Omega Omega_cocycle theta diagonalU_zero centralMinus centralMinus_sq)
open XuGap.NativePSU2947 (Omega_SU)
open XuGap.ActualFiniteSU2OverlapU01 (fundamental)
variable {k l : Shift}

theorem translate_add (k l : Shift) (x : Vec) :
    shiftVec k (shiftVec l x) = shiftVec (k+l) x := by
  funext i
  simp [shiftVec,add_assoc,add_comm,add_left_comm]

theorem translate_zero (x : Vec) : shiftVec 0 x = x := by
  funext i
  simp [shiftVec]

theorem translate_axis (i : Fin 4) (x : Vec) : shiftVec (axisWinding i) x = x+e i := by
  funext j
  simp [shiftVec,axisWinding,e,Pi.single_apply]

theorem twist_zero (x : Vec) : twistRead 0 x = 1 := by
  apply link_inj
  rw [twistRead,special_unit]
  have b : rotation 0 x = 1 := by simp [rotation,Omega,theta,winding,diagonalU_zero]
  rw [b]
  exact Units.ext rfl

theorem twist_product (k l : Shift) (x : Vec) (v : Fiber) :
    fiberAct (twistRead k (shiftVec l x)) (fiberAct (twistRead l x) v) =
      fiberAct (twistRead (k+l) x) v := by
  rw [←fiber_mul,←physical_rotation,←physical_rotation]
  change rotate (((rotation k (shiftVec l x)) * (rotation l x):U):Mat) v =
    rotate (rotation (k+l) x:Mat) v
  have w : winding (k+l) = winding k+winding l := by
    funext j
    fin_cases j <;> simp [winding,add_comm]
  rw [rotation,rotation,rotation,shift_reflect,Omega_cocycle,w]
  have t (a : ℤ) : centralMinus ^ (2*a) = 1 := by
    rw [_root_.zpow_mul,show centralMinus^(2:ℤ) = 1 by norm_cast; exact centralMinus_sq,_root_.one_zpow]
  rcases Int.even_or_odd' (winding k 0*winding l 1) with ⟨a,p|p⟩
  · rw [p,t,one_mul]
  rw [p,_root_.zpow_add,t,one_mul,zpow_one]
  have z (r : U) : ((centralMinus * r:U):Mat) = -(r:Mat) := neg_one_mul _
  rw [z,rotate_minus]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.translate_add
#print axioms XuGap.MagneticGrid.translate_zero
#print axioms XuGap.MagneticGrid.translate_axis
#print axioms XuGap.MagneticGrid.twist_zero
#print axioms XuGap.MagneticGrid.twist_product
