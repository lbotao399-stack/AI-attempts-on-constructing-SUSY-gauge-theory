import XuGap.NativeMagneticCayley947
namespace XuGap.NativeMagneticSampling947
noncomputable section
open scoped BigOperators
open Complex
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.NativeMagneticNeutralLift947 (perturbPhi perturbPhi_seam)
open XuGap.NativeMagneticPerturbCovariance947 XuGap.NativeMagneticCayley947
open XuGap.MagneticMixedDerivatives947

def phaseShift (k:Shift) (x:Vec):ℂ:=Complex.exp (2*Complex.I*(theta k x:ℂ))

theorem shiftVec_comp (k l:Shift) (x:Vec):shiftVec k (shiftVec l x)=shiftVec (k+l) x:=by
  funext i
  simp [shiftVec]
  ring

theorem shiftVec_zero (x:Vec):shiftVec 0 x=x:=by funext i; simp [shiftVec]

theorem phaseShift_zero (x:Vec):phaseShift 0 x=1:=by simp [phaseShift,theta]

theorem phaseShift_cocycle (k l:Shift) (x:Vec):
    phaseShift k (shiftVec l x)*phaseShift l x=phaseShift (k+l) x:=by
  unfold phaseShift
  rw [←Complex.exp_add,←mul_add,←Complex.ofReal_add,theta_cocycle]
  push_cast
  rw [show 2*Complex.I*((theta (k+l) x:ℂ)+(Real.pi:ℂ)*((k 0:ℂ)*(l 1:ℂ))+
      2*(Real.pi:ℂ)*((k 2:ℂ)*(l 3:ℂ)))=
      2*Complex.I*(theta (k+l) x:ℂ)+
      ((k 0*l 1+2*k 2*l 3:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) by push_cast; ring]
  rw [Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

/-- Extend the actual theta perturbation's generator seam to all
integer shifts. The central sign cancels in adjoint charge exactly. -/
theorem perturbPhi_shift (k:Shift) (x:Vec):
    perturbPhi (shiftVec k x)=phaseShift k x*perturbPhi x:=by
  let G:AddSubgroup Shift:={
    carrier:={k|∀ x,perturbPhi (shiftVec k x)=phaseShift k x*perturbPhi x}
    zero_mem':=by intro x; rw [shiftVec_zero,phaseShift_zero,one_mul]
    add_mem':=by
      intro a b ha hb x
      change perturbPhi (shiftVec (a+b) x)=phaseShift (a+b) x*perturbPhi x
      rw [←shiftVec_comp,ha,hb,←mul_assoc,phaseShift_cocycle]
    neg_mem':=by
      intro a ha x
      have h1:=ha (shiftVec (-a) x)
      rw [shiftVec_comp,add_neg_cancel,shiftVec_zero] at h1
      have h2:=phaseShift_cocycle (-a) a (shiftVec (-a) x)
      rw [shiftVec_comp,add_neg_cancel,shiftVec_zero,neg_add_cancel,phaseShift_zero] at h2
      calc
        perturbPhi (shiftVec (-a) x)=1*perturbPhi (shiftVec (-a) x):=by simp
        _=_:=by rw [←h2,mul_assoc,←h1]
  }
  have hu(j:Fin 4):(Pi.single j 1:Shift)∈G:=by
    intro y
    have hx:shiftVec (Pi.single j 1) y=y+e j:=by
      funext i
      by_cases h:i=j <;> simp [shiftVec,e,Pi.single_apply,h]
    rw [hx,perturbPhi_seam]
    unfold phaseShift
    rw [fundamental_axis_phase]
  have hk:k=∑ j:Fin 4,(k j) • (Pi.single j 1:Shift):=by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp [Pi.single_apply]
    · intro j _ hj
      simp [Pi.single_apply,Ne.symm hj]
    · simp
  have hmem:k∈G:=by
    rw [hk]
    exact G.sum_mem (fun j _=>G.zsmul_mem (hu j) _)
  exact hmem x

def forwardReferenceLink (eps h:ℝ) (i:Fin 4) (x:Vec):U :=
  ![cayleyU (-eps*h/2) (perturbPhi (x+(h/2)•e 0)),
    diagonalU (h*Real.pi*x 0),1,diagonalU (h*2*Real.pi*x 2)] i

theorem forwardReferenceLink_SU (eps h:ℝ) (i:Fin 4) (x:Vec):SU (forwardReferenceLink eps h i x):=by
  fin_cases i
  · exact cayleyU_SU _ _
  · exact diagonalU_SU _
  · exact suSubgroup.one_mem
  · exact diagonalU_SU _

/-- The actual midpoint sampled fundamental link obeys the exact
original projective chart transition for all integer shifts,
with orientation source x→target x+h e_i. -/
theorem forwardReferenceLink_shift (eps h:ℝ) (i:Fin 4) (x:Vec) (k:Shift):
    forwardReferenceLink eps h i (shiftVec k x)=
      Omega k (x+h•e i)*forwardReferenceLink eps h i x*(Omega k x)⁻¹:=by
  have ha:shiftVec k x+(h/2)•e 0=shiftVec k (x+(h/2)•e 0):=by
    funext j; simp [shiftVec,Pi.add_apply,Pi.smul_apply]; ring
  have hθ(a:ℝ):theta k (x+a•e 0)=theta k x:=by simp [theta,e,Pi.single_apply,Pi.smul_apply]
  fin_cases i
  · apply Units.ext
    change cayleyMat (-eps*h/2) (perturbPhi (shiftVec k x+(h/2)•e 0))=
      diagonalRotation (theta k (x+h•e 0))*cayleyMat (-eps*h/2) (perturbPhi (x+(h/2)•e 0))*diagonalRotation (-(theta k x))
    rw [ha,perturbPhi_shift,phaseShift,hθ,hθ,cayley_rotate]
  · change diagonalU (h*Real.pi*(shiftVec k x) 0)=_
    unfold Omega
    change diagonalU _=diagonalU (theta k (x+h•e 1))*diagonalU (h*Real.pi*x 0)*(diagonalU (theta k x))⁻¹
    rw [show (diagonalU (theta k x))⁻¹=diagonalU (-(theta k x)) from Units.ext rfl,←diagonalU_add,←diagonalU_add]
    congr 1
    simp [theta,shiftVec,e,Pi.single_apply,Pi.smul_apply]
    ring
  · change (1:U)=diagonalU (theta k (x+h•e 2))*1*(diagonalU (theta k x))⁻¹
    rw [show theta k (x+h•e 2)=theta k x by simp [theta,e,Pi.single_apply,Pi.smul_apply],mul_one,mul_inv_cancel]
  · change diagonalU (h*2*Real.pi*(shiftVec k x) 2)=diagonalU (theta k (x+h•e 3))*diagonalU (h*2*Real.pi*x 2)*(diagonalU (theta k x))⁻¹
    rw [show (diagonalU (theta k x))⁻¹=diagonalU (-(theta k x)) from Units.ext rfl,←diagonalU_add,←diagonalU_add]
    congr 1
    simp [theta,shiftVec,e,Pi.single_apply,Pi.smul_apply]
    ring
end
end XuGap.NativeMagneticSampling947
#print axioms XuGap.NativeMagneticSampling947.shiftVec_comp
#print axioms XuGap.NativeMagneticSampling947.shiftVec_zero
#print axioms XuGap.NativeMagneticSampling947.phaseShift_zero
#print axioms XuGap.NativeMagneticSampling947.phaseShift_cocycle
#print axioms XuGap.NativeMagneticSampling947.perturbPhi_shift
#print axioms XuGap.NativeMagneticSampling947.forwardReferenceLink_SU
#print axioms XuGap.NativeMagneticSampling947.forwardReferenceLink_shift
