import XuGap.ActualNativeLowApprox
import XuGap.ActualNativeHighTransfer
import XuGap.ActualLocalBox
noncomputable section
open Set Filter Topology
open scoped SchwartzMap FourierTransform
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0≤e n)
    (hp : ∀ i, 0<e i)
variable (B : 𝓢(Momentum,ℂ) → NativeCutBlocks S e)
variable (ha : ∀ f g l m i, (B (f+g)).data l m i=(B f).data l m i+(B g).data l m i)
variable (hs : ∀ (c : ℂ) f l m i, (B (c • f)).data l m i=c • (B f).data l m i)
variable (hCov : ∀ z f l m i, (B (actualShift z f)).data l m i*S.U ((e i)⁻¹ • z)=
    S.U ((e i)⁻¹ • z)*(B f).data l m i)

include ha hs hCov in
theorem nativeTestColumn_actualConeApprox (P : 𝓢(Momentum,ℂ) → ℝ)
    (hP : Continuous P) (hP0 : P 0=0)
    (hB : ∀ f l i, ‖(B f).data l 2 i‖≤P f)
    (hWindow : ∀ (f : 𝓢(Momentum,ℂ)) (K : Set ℝ), IsCompact K →
      Function.support (𝓕 ⇑f) ⊆ actualTimeProjection ⁻¹' K →
      ∃ J : ℕ, ∀ j≥J+1, ∀ i, nativeWindowData S e (B f) j 0 i=0)
    (p : 𝓢(Momentum,ℂ) → ℕ)
    (hRows : ∀ f : 𝓢(Momentum,ℂ), ∀ N : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ j k i,
      ‖nativeWindowData S e (B f) j k i‖ ≤ C*(1+(j:ℝ)+k)^(p f)/(1+|(j:ℝ)-k|)^N)
    (x : (actualJointSpectrum U S e he hp).resolution.smooth)
    (hx : (actualJointSpectrum U S e he hp).cut 1 x=(x:Hilbert U S e he))
    (η : ℝ) (hη : 0<η) (g : 𝓢(Momentum,ℂ)) (ε : ℝ) (hε : 0<ε) :
    ∃ f : 𝓢(Momentum,ℂ), tsupport ⇑f ⊆
      {x : Momentum | |actualTimeProjection x|+‖actualSpaceProjection x‖<η} ∧
      ‖(nativeFieldAct U S e he hp (B g) (p g) (hRows g) x:Hilbert U S e he)-
        nativeFieldAct U S e he hp (B f) (p f) (hRows f) x‖<ε := by
  have hTransfer (f : 𝓢(Momentum,ℂ)) (K : Set ℝ) (hK : IsCompact K)
      (hf : Function.support (𝓕 ⇑f) ⊆ actualTimeProjection ⁻¹' K) :
      ∃ R : ℕ, ∀ l i, S.cut (e i*R)*(B f).data l 2 i=(B f).data l 2 i := by
    obtain ⟨J,hJ⟩ := hWindow f K hK hf
    refine ⟨J+2,?_⟩
    exact actualNativeTransfer_of_zeroHighWindows S e he (B f) J hJ
  obtain ⟨f,hf,herr⟩ := nativeTestColumn_actualLowApprox U S e he hp B ha hs hCov
    P hP hP0 hB hTransfer p hRows x hx (η/7) (by positivity) g ε hε
  exact ⟨f,actualLocalBox_strictCone (by linarith) f hf,herr⟩

#print axioms XuGap.ActualUltraPreHilbert.nativeTestColumn_actualConeApprox
end ActualUltraPreHilbert
end XuGap
