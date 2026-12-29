import XuGap.OriginalFlatDoubledCancellation944

/-! Literal forward components of November (8.34), using the same
T, A0, actual modified metrics and doubled rows as the adjoint identity. -/
noncomputable section
namespace XuGap
open Matrix
open scoped Matrix BigOperators
variable {U V F C Jf Jc:Type*}

theorem originalFlatDoubledForwardFine944
    [Fintype U] [Fintype V] [Fintype F] [Fintype Jc]
    (J:Matrix Jf U ℂ) (Hi H:Matrix U U ℂ) (T:Matrix U V ℂ)
    (J0:Matrix Jc V ℂ) (H0:Matrix V V ℂ)
    (d:Matrix U F ℂ) (d0:Matrix V C ℂ) (A0:Matrix F C ℂ)
    (hJ0:J0ᴴ*J0*d0=H0*d0) (hT:T*(H0*d0)=H*d*A0)
    (hHi:Hi*(H*d)=d):
    originalFlatDoubledFine944 J Hi T J0*(J0*d0)=J*d*A0:=by
  unfold originalFlatDoubledFine944
  calc
    _=J*(Hi*(T*(J0ᴴ*J0*d0))) := by simp only [Matrix.mul_assoc]
    _=J*(Hi*(H*d*A0)):=by rw [hJ0,hT]
    _=_:=by rw [←Matrix.mul_assoc Hi (H*d) A0,hHi,←Matrix.mul_assoc J d A0]

theorem originalFlatDoubledForwardNoise944
    [Fintype V] [Fintype Jc]
    (s:ℂ) (J0:Matrix Jc V ℂ) (H0:Matrix V V ℂ)
    (d0:Matrix V C ℂ) (K0:Matrix C C ℂ)
    (hJ0:J0ᴴ*J0*d0=H0*d0) (hK0:d0ᴴ*H0*d0=K0):
    originalFlatDoubledNoise944 s d0 J0*(J0*d0)=s • K0:=by
  unfold originalFlatDoubledNoise944
  rw [Matrix.smul_mul]
  congr 1
  calc
    _=d0ᴴ*(J0ᴴ*J0*d0):=by simp only [Matrix.mul_assoc]
    _=_:=by rw [hJ0,←Matrix.mul_assoc,hK0]

/-- Entire fine row on the same tree displacement, not an energy minimum. -/
theorem originalFlatAffineFineZero944
    [Fintype U] [Fintype F] [Fintype Jc] [Fintype V]
    (J:Matrix Jf U ℂ) (d:Matrix U F ℂ) (Atr Tcp:Matrix F C ℂ)
    (Mf:Matrix Jf Jc ℂ) (J0:Matrix Jc V ℂ) (d0:Matrix V C ℂ)
    (hMf:Mf*(J0*d0)=J*d*Atr):
    (J*d)*(Atr-Tcp)+(J*d*Tcp-Mf*(J0*d0))=0:=by
  rw [hMf,Matrix.mul_sub]
  abel

theorem originalFlatAffineNoiseZero944
    [Fintype F] [DecidableEq C] [Fintype Jc] [Fintype V]
    (Qr:Matrix C F ℂ) (Atr Tcp:Matrix F C ℂ)
    (Mn:Matrix C Jc ℂ) (J0:Matrix Jc V ℂ) (d0:Matrix V C ℂ)
    (K0:Matrix C C ℂ) (t s κi:ℂ) (ht:t*κi=s)
    (hQ:Qr*Atr=1-κi • K0) (hMn:Mn*(J0*d0)=s • K0):
    (-t) • (Qr*(Atr-Tcp)) + (t • (1-Qr*Tcp)-Mn*(J0*d0))=0:=by
  rw [hMn,Matrix.mul_sub,hQ,neg_smul,smul_sub,smul_sub,smul_sub,smul_smul,ht]
  abel

#print axioms originalFlatDoubledForwardFine944
#print axioms originalFlatDoubledForwardNoise944
#print axioms originalFlatAffineFineZero944
#print axioms originalFlatAffineNoiseZero944
end XuGap
