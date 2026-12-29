import XuGap.OriginalFlatDoubledResponse944
import XuGap.OriginalFlatTreeStationarity944

/-! Actual good empty-seed flat row identity (10.28), on the literal
tree correction Atr and copied coarse links Tcp. Both row components
are zero, with the actual forward doubled map (8.34), not merely the
normal equations of the reference energy. -/
noncomputable section
namespace XuGap
open Matrix
open scoped Matrix BigOperators
variable {U V F C Jf Jc X W:Type*}

theorem originalFlatActualAffineRows944
    [Fintype U] [Fintype V] [Fintype F] [Fintype C] [DecidableEq C]
    [Fintype Jc] [Fintype X] [Fintype W]
    (J:Matrix Jf U ℂ) (Hi H:Matrix U U ℂ) (T:Matrix U V ℂ)
    (J0:Matrix Jc V ℂ) (H0:Matrix V V ℂ)
    (d1:Matrix U F ℂ) (d1c:Matrix V C ℂ)
    (A0 Tcp:Matrix F C ℂ) (d:Matrix F X ℂ) (φ:Matrix X C ℂ)
    (Q Qr:Matrix C F ℂ) (dc:Matrix C W ℂ) (ψ:Matrix W F ℂ)
    (root:Matrix W X ℂ) (K0:Matrix C C ℂ) (t s κi:ℂ)
    (ht:t*κi=s)
    (hJ0:J0ᴴ*J0*d1c=H0*d1c)
    (hT:T*(H0*d1c)=H*d1*A0)
    (hHi:Hi*(H*d1)=d1) (hK:d1cᴴ*H0*d1c=K0)
    (hQ:Qr=Q+dc*ψ) (hroot:Qr*d=dc*root)
    (hφ:root*φ= -(ψ*A0)) (hd:d1*d=0)
    (hA:Q*A0=1-κi • K0):
    let Atr:=originalFlatTreeColumn944 A0 d φ
    let Mf:=originalFlatDoubledFine944 J Hi T J0
    let Mn:=originalFlatDoubledNoise944 s d1c J0
    let alin:=Atr-Tcp
    ((J*d1)*alin+(J*d1*Tcp-Mf*(J0*d1c))=0) ∧
      ((-t) • (Qr*alin)+(t • (1-Qr*Tcp)-Mn*(J0*d1c))=0):=by
  intro Atr Mf Mn alin
  have hAtrd:d1*Atr=d1*A0:=originalFlatTreeCurvature944 A0 d φ d1 hd
  have hAtrQ:Qr*Atr=1-κi • K0:=by
    change Qr*originalFlatTreeColumn944 A0 d φ=_
    rw [originalFlatTreeCoarse944 A0 d φ Q Qr dc ψ root hQ hroot hφ,hA]
  have hMf:Mf*(J0*d1c)=J*d1*Atr:=by
    calc
      _=J*d1*A0:=originalFlatDoubledForwardFine944 J Hi H T J0 H0 d1 d1c A0 hJ0 hT hHi
      _=_:=by rw [Matrix.mul_assoc J d1 A0,Matrix.mul_assoc J d1 Atr,hAtrd]
  have hMn:Mn*(J0*d1c)=s • K0:=
    originalFlatDoubledForwardNoise944 s J0 H0 d1c K0 hJ0 hK
  exact ⟨originalFlatAffineFineZero944 J d1 Atr Tcp Mf J0 d1c hMf,
    originalFlatAffineNoiseZero944 Qr Atr Tcp Mn J0 d1c K0 t s κi ht hAtrQ hMn⟩

/-- The stored positive-coordinate displacement is used for every
orientation channel. Output transport and the actual square-root
channel weight preserve the already common component residual. -/
theorem originalFlatAffineAllChannels944 {Gf Gc I:Type*}
    [Fintype Jf] [Fintype C]
    (fineRes:Matrix Jf C ℂ) (noiseRes:Matrix C C ℂ)
    (fineAct:I→Matrix Gf Jf ℂ) (noiseAct:I→Matrix Gc C ℂ) (w:I→ℂ)
    (hf:fineRes=0) (hn:noiseRes=0):
    ∀ i,w i • (fineAct i*fineRes)=0 ∧ w i • (noiseAct i*noiseRes)=0:=by
  intro i
  rw [hf,hn,Matrix.mul_zero,Matrix.mul_zero,smul_zero,smul_zero]
  exact ⟨rfl,rfl⟩

#print axioms originalFlatActualAffineRows944
#print axioms originalFlatAffineAllChannels944
end XuGap
