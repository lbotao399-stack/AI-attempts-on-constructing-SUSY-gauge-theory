import XuGap.OriginalFlatDoubledGram944

/-! Original November full doubled Gram identity, using the actual
positive completion's same matrices and exact complementary
factorization. No independent target M,N or harmonic projection. -/
namespace XuGap
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {U V F C Jf Jc U3 V3:Type*}
 [Fintype U] [Fintype V] [Fintype F] [Fintype C] [Fintype Jf] [Fintype Jc] [Fintype U3] [Fintype V3]
 [DecidableEq U] [DecidableEq V] [DecidableEq Jc]

omit [Fintype V] [Fintype F] [Fintype C] [Fintype Jf] [Fintype Jc] [Fintype V3] [DecidableEq V] [DecidableEq Jc] in
theorem originalFlatModifiedInverseCurvature944 (H Hi:Matrix U U ℂ) (d:Matrix U F ℂ)
    (d2:Matrix U3 U ℂ) (ζ:ℂ) (hI:Hi*H=1) (hd:d2*d=0):
    (Hi+ζ • (Hi*d2ᴴ*d2*Hi))*(H*d)=d:=by
  rw [Matrix.add_mul,Matrix.smul_mul,←Matrix.mul_assoc Hi H d,hI,Matrix.one_mul]
  have hzero:(Hi*d2ᴴ*d2*Hi)*(H*d)=0:=by
    calc
      _=Hi*d2ᴴ*d2*(Hi*H)*d:=by simp only [Matrix.mul_assoc]
      _=Hi*d2ᴴ*(d2*d):=by rw [hI,Matrix.mul_one,Matrix.mul_assoc]
      _=0:=by rw [hd,Matrix.mul_zero]
  rw [hzero,smul_zero,add_zero]

omit [Fintype F] [Fintype U3] in
theorem originalFlatDoubledComplete944
    (J:Matrix Jf U ℂ) (Hi:Matrix U U ℂ) (T:Matrix U V ℂ)
    (J0:Matrix Jc V ℂ) (H0i:Matrix V V ℂ) (d0:Matrix V C ℂ)
    (d2:Matrix V3 V ℂ) (C3 Croot:Matrix V3 V3 ℂ) (s κi:ℂ)
    (hHi:Hiᴴ=Hi) (hI:Hi*(Jᴴ*J)=1) (hH0i:H0iᴴ=H0i)
    (hL:H0i*(J0ᴴ*J0)=1) (hR:(J0ᴴ*J0)*H0i=1) (hs:star s*s=κi)
    (hC:Crootᴴ*Croot=C3)
    (hZ:d2ᴴ*C3*d2=(J0ᴴ*J0)*(originalFlatDeficit944 Hi H0i T d0 κi)*(J0ᴴ*J0)):
    let Mf:=originalFlatDoubledFine944 J Hi T J0
    let Mn:=originalFlatDoubledNoise944 s d0 J0
    let P:=originalFlatDoubledProjection944 J0 H0i
    let N3:=Croot*d2*H0i*J0ᴴ
    Mfᴴ*Mf+Mnᴴ*Mn+(1-P)ᴴ*(1-P)+N3ᴴ*N3=1:=by
  dsimp only
  rw [originalFlatFineGram944 J Hi T J0 hHi hI,originalFlatNoiseGram944 s κi d0 J0 hs,
    originalFlatComplementGram944 _ (originalFlatProjectionHermitian944 J0 H0i hH0i)
      (originalFlatProjectionSquare944 J0 H0i hL),
    originalFlatThreeFormGram944 J0 (J0ᴴ*J0) H0i _ d2 C3 Croot hH0i hL hR hC hZ]
  unfold originalFlatDoubledProjection944 originalFlatDeficit944
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]
  abel

#print axioms originalFlatModifiedInverseCurvature944
#print axioms originalFlatDoubledComplete944
end
end XuGap
