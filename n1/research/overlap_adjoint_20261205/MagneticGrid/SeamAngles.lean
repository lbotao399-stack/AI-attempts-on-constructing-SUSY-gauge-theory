import ColorModes
import CovariantSeam
import BoxSteps

/-!
# Scalar angles of the original periodic P seam at zero perturbation
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 460000
set_option maxRecDepth 4000

open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 coord advance)
open XuGap.MagneticSpin947 (Spin)
open XuGap.NativeFourier947 (stdChar_norm stdChar_star)
open scoped ComplexConjugate
variable {n t : ℕ} [NeZero n] [NeZero t]

def seamAngle (x : Site n) (i : Fin 4) : ℝ :=
  (n:ℝ)⁻¹ * edgeAngle (vertex x) i + twistAngle (wind x i) (vertex (advance x i))

theorem seam_diagonal (x : Site n) (i : Fin 4) :
    seam (reference 0 n) (x,i) = diagonalRead (seamAngle x i) := by
  apply link_inj
  rw [forward_link,diagonalRead,special_unit,seamAngle,diagonalU_add,edge]
  simp [chargeEntry,cayley_zero,rotation,Omega,twistAngle]

theorem angle_first (x : Site n) :
    seamAngle x 0 =
      if x.1.val+1=n then Real.pi*((x.2.1.val:ℝ)/n) else 0 := by
  by_cases h : x.1.val+1=n <;>
    simp [seamAngle,edgeAngle,vertex,wind,twistAngle,theta,winding,reflected,
      e,Pi.single_apply,advance,coord,h]

theorem angle_second (x : Site n) :
    seamAngle x 1 = (n:ℝ)⁻¹ * (-Real.pi * ((x.1.val:ℝ)/n)) := by
  by_cases h : x.2.1.val+1=n <;>
    simp [seamAngle,edgeAngle,vertex,wind,twistAngle,theta,winding,reflected,
      e,Pi.single_apply,advance,coord,h]

theorem angle_third (x : Site n) :
    seamAngle x 2 =
      if x.2.2.1.val+1=n then Real.pi*(-2*((x.2.2.2.val:ℝ)/n)) else 0 := by
  by_cases h : x.2.2.1.val+1=n <;>
    simp [seamAngle,edgeAngle,vertex,wind,twistAngle,theta,winding,reflected,
      e,Pi.single_apply,advance,coord,h]

theorem angle_fourth (x : Site n) :
    seamAngle x 3 = (n:ℝ)⁻¹ * (Real.pi * (2*((x.2.2.1.val:ℝ)/n))) := by
  by_cases h : x.2.2.2.val+1=n <;>
    simp [seamAngle,edgeAngle,vertex,wind,twistAngle,theta,winding,reflected,
      e,Pi.single_apply,advance,coord,h]

theorem fin_val (x : Fin n) : (ZMod.finEquiv n x).val = x.val := by
  cases n
  · exact x.elim0
  · rfl

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.seam_diagonal
#print axioms XuGap.MagneticGrid.angle_first
#print axioms XuGap.MagneticGrid.angle_second
#print axioms XuGap.MagneticGrid.angle_third
#print axioms XuGap.MagneticGrid.angle_fourth
#print axioms XuGap.MagneticGrid.fin_val
