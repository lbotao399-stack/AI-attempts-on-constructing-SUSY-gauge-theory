import XuGap.OriginalFlatPositiveDeficit944

/-! Original (8.33): Gram identities for the SAME actual doubled row
components and positive factor, including full harmonic complement.
The spectral construction of the positive factors is the analytic
source; these exact finite products do not assume the target identity. -/
namespace XuGap
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {U V C Jf Jc V3:Type*}
 [Fintype U] [Fintype V] [Fintype C] [Fintype Jf] [Fintype Jc] [Fintype V3]
 [DecidableEq U] [DecidableEq V] [DecidableEq Jc]

omit [Fintype C] [Fintype V3] [DecidableEq V] [DecidableEq Jc] [Fintype Jc] in
theorem originalFlatFineGram944
    (J:Matrix Jf U ℂ) (Hi:Matrix U U ℂ) (T:Matrix U V ℂ) (J0:Matrix Jc V ℂ)
    (hHi:Hiᴴ=Hi) (hI:Hi*(Jᴴ*J)=1):
    (originalFlatDoubledFine944 J Hi T J0)ᴴ*(originalFlatDoubledFine944 J Hi T J0)=
      J0*(Tᴴ*Hi*T)*J0ᴴ:=by
  unfold originalFlatDoubledFine944
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hHi]
  calc
    _=J0*Tᴴ*(Hi*(Jᴴ*J)*Hi)*T*J0ᴴ:=by simp only [Matrix.mul_assoc]
    _=J0*(Tᴴ*Hi*T)*J0ᴴ:=by rw [hI,Matrix.one_mul]; simp only [Matrix.mul_assoc]

omit [Fintype U] [Fintype Jf] [Fintype V3] [DecidableEq U] [DecidableEq V] [DecidableEq Jc] [Fintype Jc] in
theorem originalFlatNoiseGram944 (s κi:ℂ) (d0:Matrix V C ℂ) (J0:Matrix Jc V ℂ)
    (hs:star s*s=κi):
    (originalFlatDoubledNoise944 s d0 J0)ᴴ*(originalFlatDoubledNoise944 s d0 J0)=
      J0*(κi • (d0*d0ᴴ))*J0ᴴ:=by
  unfold originalFlatDoubledNoise944
  simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hs]
  simp only [Matrix.mul_assoc,Matrix.mul_smul,Matrix.smul_mul]

def originalFlatDoubledProjection944 (J0:Matrix Jc V ℂ) (H0i:Matrix V V ℂ):Matrix Jc Jc ℂ:=J0*H0i*J0ᴴ

omit [Fintype U] [Fintype C] [Fintype Jf] [Fintype V3] [DecidableEq U] [DecidableEq Jc] in
theorem originalFlatProjectionSquare944 (J0:Matrix Jc V ℂ) (H0i:Matrix V V ℂ)
    (h: H0i*(J0ᴴ*J0)=1):
    (originalFlatDoubledProjection944 J0 H0i)*(originalFlatDoubledProjection944 J0 H0i)=
      originalFlatDoubledProjection944 J0 H0i:=by
  unfold originalFlatDoubledProjection944
  calc
    _=J0*(H0i*(J0ᴴ*J0))*H0i*J0ᴴ:=by simp only [Matrix.mul_assoc]
    _=_:=by rw [h,Matrix.mul_one]

omit [Fintype U] [Fintype C] [Fintype Jf] [Fintype V3] [DecidableEq U] [DecidableEq V] [DecidableEq Jc] [Fintype Jc] in
theorem originalFlatProjectionHermitian944 (J0:Matrix Jc V ℂ) (H0i:Matrix V V ℂ) (h:H0iᴴ=H0i):
    (originalFlatDoubledProjection944 J0 H0i)ᴴ=originalFlatDoubledProjection944 J0 H0i:=by
  unfold originalFlatDoubledProjection944
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,h,Matrix.mul_assoc]

omit [Fintype U] [Fintype C] [Fintype Jf] [Fintype V3] [DecidableEq U] [DecidableEq V] in
theorem originalFlatComplementGram944 (P:Matrix Jc Jc ℂ) (hP:Pᴴ=P) (hP2:P*P=P):
    (1-P)ᴴ*(1-P)=1-P:=by
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hP,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_sub,Matrix.one_mul,Matrix.one_mul,Matrix.mul_one,hP2,sub_self,sub_zero]

omit [Fintype U] [Fintype C] [Fintype Jf] [DecidableEq U] [DecidableEq Jc] [Fintype Jc] in
theorem originalFlatThreeFormGram944
    (J0:Matrix Jc V ℂ) (H0 H0i Z:Matrix V V ℂ) (d2:Matrix V3 V ℂ)
    (C3 Croot:Matrix V3 V3 ℂ)
    (hHi:H0iᴴ=H0i) (hL:H0i*H0=1) (hR:H0*H0i=1)
    (hC:Crootᴴ*Croot=C3) (hZ:d2ᴴ*C3*d2=H0*Z*H0):
    (Croot*d2*H0i*J0ᴴ)ᴴ*(Croot*d2*H0i*J0ᴴ)=J0*Z*J0ᴴ:=by
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hHi]
  calc
    _=J0*H0i*(d2ᴴ*(Crootᴴ*Croot)*d2)*H0i*J0ᴴ:=by simp only [Matrix.mul_assoc]
    _=J0*H0i*(H0*Z*H0)*H0i*J0ᴴ:=by rw [hC,hZ]
    _=J0*(H0i*H0)*Z*(H0*H0i)*J0ᴴ:=by simp only [Matrix.mul_assoc]
    _=_:=by rw [hL,hR,Matrix.mul_one,Matrix.mul_one]

#print axioms originalFlatFineGram944
#print axioms originalFlatNoiseGram944
#print axioms originalFlatProjectionSquare944
#print axioms originalFlatProjectionHermitian944
#print axioms originalFlatComplementGram944
#print axioms originalFlatThreeFormGram944
end
end XuGap
