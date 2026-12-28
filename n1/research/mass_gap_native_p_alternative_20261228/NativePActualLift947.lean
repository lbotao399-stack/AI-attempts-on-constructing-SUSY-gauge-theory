import XuGap.NativePSU2947
import XuGap.NativeMagneticAdmissibleLift947
namespace XuGap.NativePActualLift947
noncomputable section
open XuGap.NativePTransitions947 XuGap.NativePTransitionCocycle947 XuGap.NativePSU2947 XuGap.NativeMagneticAdmissibleLift947

def nativeFrame (base:Vec→U) (x:Vec) (k:Shift):U :=reframe gamma Omega base x k

theorem nativeFrame_SU (base:Vec→U) (hb:∀ x,SU (base x)) (x:Vec) (k:Shift):SU (nativeFrame base x k):=
  SU_mul (SU_mul (gamma_SU k) (hb x)) (SU_inv (Omega_SU k x))

theorem nativeFrame_shift (base:Vec→U) (x:Vec) (l k:Shift):
    nativeFrame base x (l+k)=gamma l*nativeFrame base x k*(Omega l (shiftVec k x))⁻¹:=
  reframe_shift shiftVec gamma Omega (fun l k=>centralMinus^(l 0*k 1)) base gamma_cocycle Omega_cocycle gamma_sign_central x l k

def nativeLiftedLink (base:Vec→U) (x y:Vec) (kx ky:Shift) (u:U):U :=
  framedLink (nativeFrame base x kx) u (nativeFrame base y ky)

theorem nativeLiftedLink_SU (base:Vec→U) (hb:∀ x,SU (base x)) (x y:Vec) (kx ky:Shift) (u:U) (hu:SU u):
    SU (nativeLiftedLink base x y kx ky u):=
  SU_mul (SU_mul (nativeFrame_SU base hb y ky) hu) (SU_inv (nativeFrame_SU base hb x kx))

/-- Exact original constant P twist for arbitrary sampled
fundamental SU(2) model links with the smooth reference cocycle.
The vertex frame is unconstrained at the representative grid,
and no continuum equivalence to the old clutched connection
is needed. -/
theorem nativeLiftedLink_twist (base:Vec→U) (x y:Vec) (kx ky l:Shift) (u:U) :
    nativeLiftedLink base x y (l+kx) (l+ky) (Omega l (shiftVec ky y)*u*(Omega l (shiftVec kx x))⁻¹)=
      gamma l*nativeLiftedLink base x y kx ky u*(gamma l)⁻¹:=
  native_reframed_link_shift shiftVec gamma Omega (fun l k=>centralMinus^(l 0*k 1))
    base gamma_cocycle Omega_cocycle gamma_sign_central x y kx ky l u

end
end XuGap.NativePActualLift947
#print axioms XuGap.NativePActualLift947.nativeFrame_SU
#print axioms XuGap.NativePActualLift947.nativeFrame_shift
#print axioms XuGap.NativePActualLift947.nativeLiftedLink_SU
#print axioms XuGap.NativePActualLift947.nativeLiftedLink_twist
