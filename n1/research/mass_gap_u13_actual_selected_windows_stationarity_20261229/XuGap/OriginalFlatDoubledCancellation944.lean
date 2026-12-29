import XuGap.OriginalFlatDualColumn944
import Mathlib.Data.Matrix.ConjTranspose

/-! Actual doubled row components in (8.33) and the two
stationarity cancellations in (8.34). The positive Gram
factorization of the complementary map remains separate. -/
noncomputable section
namespace XuGap
open Matrix
open scoped Matrix BigOperators
variable {U V F C Jf Jc:Type*}
 [Fintype U] [Fintype V] [Fintype F] [Fintype C]
 [Fintype Jf] [Fintype Jc]

def originalFlatDoubledFine944 (J:Matrix Jf U ℂ) (Hi:Matrix U U ℂ)
    (T:Matrix U V ℂ) (J0:Matrix Jc V ℂ):Matrix Jf Jc ℂ :=
  J*Hi*T*J0ᴴ

def originalFlatDoubledNoise944 (s:ℂ) (d0:Matrix V C ℂ)
    (J0:Matrix Jc V ℂ):Matrix C Jc ℂ :=
  s • (d0ᴴ*J0ᴴ)

omit [Fintype F] [Fintype Jc] in
theorem originalFlatDoubledAdjointFine944
    (J:Matrix Jf U ℂ) (Hi:Matrix U U ℂ) (T:Matrix U V ℂ)
    (J0:Matrix Jc V ℂ) (d:Matrix U F ℂ) (d0:Matrix V C ℂ)
    (Q:Matrix C F ℂ)
    (hHi:Hiᴴ*(Jᴴ*J*d)=d) (hT:Tᴴ*d=d0*Q):
    (originalFlatDoubledFine944 J Hi T J0)ᴴ*(J*d)=J0*d0*Q:=by
  unfold originalFlatDoubledFine944
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  calc
    _=J0*(Tᴴ*(Hiᴴ*(Jᴴ*J*d))) := by simp only [Matrix.mul_assoc]
    _=_:=by rw [hHi,hT,Matrix.mul_assoc]

omit [Fintype U] [Fintype F] [Fintype Jf] [Fintype Jc] [Fintype C] in
theorem originalFlatDoubledAdjointNoise944 (s t:ℂ) (d0:Matrix V C ℂ)
    (J0:Matrix Jc V ℂ) (hs:t*star s=1):
    t • (originalFlatDoubledNoise944 s d0 J0)ᴴ=J0*d0:=by
  unfold originalFlatDoubledNoise944
  rw [Matrix.conjTranspose_smul,smul_smul,hs,one_smul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_conjTranspose]

omit [Fintype F] [Fintype Jc] in
theorem originalFlatDoubledCancel944
    (J:Matrix Jf U ℂ) (Hi:Matrix U U ℂ) (T:Matrix U V ℂ)
    (J0:Matrix Jc V ℂ) (d:Matrix U F ℂ) (d0:Matrix V C ℂ)
    (Q:Matrix C F ℂ) (s t:ℂ)
    (hHi:Hiᴴ*(Jᴴ*J*d)=d) (hT:Tᴴ*d=d0*Q) (hs:t*star s=1):
    (originalFlatDoubledFine944 J Hi T J0)ᴴ*(J*d) +
      (originalFlatDoubledNoise944 s d0 J0)ᴴ*((-t) • Q)=0:=by
  rw [originalFlatDoubledAdjointFine944 J Hi T J0 d d0 Q hHi hT]
  rw [Matrix.mul_smul,neg_smul]
  rw [←Matrix.smul_mul,originalFlatDoubledAdjointNoise944 s t d0 J0 hs,add_neg_cancel]

#print axioms originalFlatDoubledAdjointFine944
#print axioms originalFlatDoubledAdjointNoise944
#print axioms originalFlatDoubledCancel944
end XuGap
