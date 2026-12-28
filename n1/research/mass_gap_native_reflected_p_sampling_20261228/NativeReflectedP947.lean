import XuGap.NativeMagneticSampling947
import XuGap.NativePTransitionCocycle947
namespace XuGap.NativeReflectedP947
noncomputable section
open scoped Matrix
open XuGap.NativePTransitions947 XuGap.NativePTransitionCocycle947
open XuGap.NativeMagneticSampling947 XuGap.NativePSU2947
open XuGap.MagneticMixedDerivatives947

/-- Original Band's reflection in coordinate3, preserving plane12
center twist and changing the even complementary abelian flux sign. -/
def R (x:Vec):Vec:=fun i=>if i=2 then -x i else x i
def RK (k:Shift):Shift:=fun i=>if i=2 then -k i else k i

theorem R_square (x:Vec):R (R x)=x:=by funext i;by_cases hi:i=2 <;> simp [R,hi]
theorem RK_add (k l:Shift):RK (k+l)=RK k+RK l:=by
  funext i
  by_cases hi:i=2 <;> simp [RK,hi,add_comm]
theorem R_shift (k:Shift) (x:Vec):R (shiftVec k x)=shiftVec (RK k) (R x):=by
  funext i
  by_cases hi:i=2 <;> simp [R,RK,shiftVec,hi,add_comm]

def OmegaR (k:Shift) (x:Vec):U:=Omega (RK k) (R x)

theorem theta_reflected (k:Shift) (x:Vec):
    theta (RK k) (R x)=Real.pi*((k 0:ℝ)*x 1-2*(k 2:ℝ)*x 3):=by
  simp [theta,R,RK]
  ring_nf
  simp

/-- Exact reflected original projective central multiplier b12=1,
b34=0; reflected flux −2 is still even, not a second twist. -/
theorem OmegaR_cocycle (k l:Shift) (x:Vec):
    OmegaR k (shiftVec l x)*OmegaR l x=
      centralMinus^(k 0*l 1)*OmegaR (k+l) x:=by
  unfold OmegaR
  rw [R_shift,Omega_cocycle,←RK_add]
  simp [RK]

def forwardReflectedLink (eps h:ℝ) (i:Fin 4) (x:Vec):U:=
  forwardReferenceLink eps h i (R x)

theorem reflectedLink_SU (eps h:ℝ) (i:Fin 4) (x:Vec):
    SU (forwardReflectedLink eps h i x):=forwardReferenceLink_SU _ _ _ _

theorem R_forward (x:Vec) (h:ℝ) (i:Fin 4) (hi:i≠2):
    R (x+h•e i)=R x+h•e i:=by
  funext j
  by_cases hj:j=2
  · subst j
    simp [R,e,Pi.single_apply,Ne.symm hi]
  · simp [R,hj]

/-- Actual reflected reference links have the same literal P
cocycle as the original source; axis2 is the identity link. -/
theorem reflectedLink_shift (eps h:ℝ) (i:Fin 4) (x:Vec) (k:Shift):
    forwardReflectedLink eps h i (shiftVec k x)=
      OmegaR k (x+h•e i)*forwardReflectedLink eps h i x*(OmegaR k x)⁻¹:=by
  unfold forwardReflectedLink OmegaR
  rw [R_shift,forwardReferenceLink_shift]
  by_cases hi:i=2
  · subst i
    congr 1
  · rw [R_forward x h i hi]

end
end XuGap.NativeReflectedP947
#print axioms XuGap.NativeReflectedP947.R_square
#print axioms XuGap.NativeReflectedP947.RK_add
#print axioms XuGap.NativeReflectedP947.R_shift
#print axioms XuGap.NativeReflectedP947.theta_reflected
#print axioms XuGap.NativeReflectedP947.OmegaR_cocycle
#print axioms XuGap.NativeReflectedP947.reflectedLink_SU
#print axioms XuGap.NativeReflectedP947.R_forward
#print axioms XuGap.NativeReflectedP947.reflectedLink_shift
