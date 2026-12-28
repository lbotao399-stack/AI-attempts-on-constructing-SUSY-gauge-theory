import XuGap.NativeReflectedActualLift947
namespace XuGap.NativeReflectedLiftConjugacy947
noncomputable section
open XuGap.NativePTransitions947 XuGap.NativePActualLift947
open XuGap.NativeMagneticAdmissibleLift947 XuGap.NativeMagneticSampling947
open XuGap.NativeReflectedP947 XuGap.NativeReflectedActualLift947
open XuGap.MagneticMixedDerivatives947

theorem gamma_RK (k:Shift):gamma (RK k)=gamma k:=by
  simp [gamma,RK]

/-- Match actual representative frames once under reflection; all
integer translates then agree under the same original constant Γ
and smooth reference Ω, without an arbitrary gauge adjustment. -/
theorem nativeFrameR_reflection (base:Vec→U) (x:Vec) (k:Shift):
    nativeFrameR (fun y=>base (R y)) x k=
      reframe gamma Omega base (R x) (RK k):=by
  unfold nativeFrameR reframe OmegaR
  rw [gamma_RK]

theorem reflected_framedLink (base:Vec→U) (x y:Vec) (kx ky:Shift) (u:U):
    nativeLiftedLinkR (fun z=>base (R z)) x y kx ky u=
      framedLink (reframe gamma Omega base (R x) (RK kx)) u
        (reframe gamma Omega base (R y) (RK ky)):=by
  unfold nativeLiftedLinkR
  rw [nativeFrameR_reflection,nativeFrameR_reflection]

theorem R_forward_axis2 (x:Vec) (h:ℝ):
    R (x+h•e (2:Fin 4))=R x-h•e (2:Fin 4):=by
  funext i
  by_cases hi:i=2 <;> simp [R,hi,e,Pi.single_apply,sub_eq_add_neg,add_comm]

theorem forwardReference_axis2_identity (eps h:ℝ) (x:Vec):
    forwardReferenceLink eps h 2 x=1:=by
  simp [forwardReferenceLink]

/-- In the reflected axis only, the true signed traversal reverses
the third coordinate path. Its reference link is exactly identity,
including its inverse at the true shifted source. -/
theorem reflected_axis2_backward (eps h:ℝ) (x:Vec):
    forwardReflectedLink eps h 2 x=
      (forwardReferenceLink eps h 2 (R x-h•e (2:Fin 4)))⁻¹:=by
  unfold forwardReflectedLink
  rw [forwardReference_axis2_identity,forwardReference_axis2_identity,inv_one]

end
end XuGap.NativeReflectedLiftConjugacy947
#print axioms XuGap.NativeReflectedLiftConjugacy947.gamma_RK
#print axioms XuGap.NativeReflectedLiftConjugacy947.nativeFrameR_reflection
#print axioms XuGap.NativeReflectedLiftConjugacy947.reflected_framedLink
#print axioms XuGap.NativeReflectedLiftConjugacy947.R_forward_axis2
#print axioms XuGap.NativeReflectedLiftConjugacy947.forwardReference_axis2_identity
#print axioms XuGap.NativeReflectedLiftConjugacy947.reflected_axis2_backward
