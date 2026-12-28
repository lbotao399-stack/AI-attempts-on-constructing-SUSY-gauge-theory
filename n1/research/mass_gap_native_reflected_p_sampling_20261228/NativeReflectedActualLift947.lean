import XuGap.NativeReflectedP947
import XuGap.NativePActualLift947
namespace XuGap.NativeReflectedActualLift947
noncomputable section
open XuGap.NativePTransitions947 XuGap.NativePTransitionCocycle947 XuGap.NativePSU2947
open XuGap.NativeMagneticAdmissibleLift947 XuGap.NativeReflectedP947

def nativeFrameR (base:Vec→U) (x:Vec) (k:Shift):U:=reframe gamma OmegaR base x k

theorem nativeFrameR_SU (base:Vec→U) (hb:∀ x,SU (base x)) (x:Vec) (k:Shift):
    SU (nativeFrameR base x k):=
  SU_mul (SU_mul (gamma_SU k) (hb x)) (SU_inv (Omega_SU (RK k) (R x)))

theorem nativeFrameR_shift (base:Vec→U) (x:Vec) (l k:Shift):
    nativeFrameR base x (l+k)=gamma l*nativeFrameR base x k*(OmegaR l (shiftVec k x))⁻¹:=
  reframe_shift shiftVec gamma OmegaR (fun l k=>centralMinus^(l 0*k 1)) base gamma_cocycle OmegaR_cocycle gamma_sign_central x l k

def nativeLiftedLinkR (base:Vec→U) (x y:Vec) (kx ky:Shift) (u:U):U:=
  framedLink (nativeFrameR base x kx) u (nativeFrameR base y ky)

theorem nativeLiftedLinkR_SU (base:Vec→U) (hb:∀ x,SU (base x)) (x y:Vec) (kx ky:Shift) (u:U) (hu:SU u):
    SU (nativeLiftedLinkR base x y kx ky u):=
  SU_mul (SU_mul (nativeFrameR_SU base hb y ky) hu) (SU_inv (nativeFrameR_SU base hb x kx))

/-- Original constant P twist for the reflected actual preferred
plus reference. This is independent of the arbitrary representative
vertex frames and does not change the physical auxiliary measure. -/
theorem nativeLiftedLinkR_twist (base:Vec→U) (x y:Vec) (kx ky l:Shift) (u:U):
    nativeLiftedLinkR base x y (l+kx) (l+ky) (OmegaR l (shiftVec ky y)*u*(OmegaR l (shiftVec kx x))⁻¹)=
      gamma l*nativeLiftedLinkR base x y kx ky u*(gamma l)⁻¹:=
  native_reframed_link_shift shiftVec gamma OmegaR (fun l k=>centralMinus^(l 0*k 1))
    base gamma_cocycle OmegaR_cocycle gamma_sign_central x y kx ky l u

end
end XuGap.NativeReflectedActualLift947
#print axioms XuGap.NativeReflectedActualLift947.nativeFrameR_SU
#print axioms XuGap.NativeReflectedActualLift947.nativeFrameR_shift
#print axioms XuGap.NativeReflectedActualLift947.nativeLiftedLinkR_SU
#print axioms XuGap.NativeReflectedActualLift947.nativeLiftedLinkR_twist
