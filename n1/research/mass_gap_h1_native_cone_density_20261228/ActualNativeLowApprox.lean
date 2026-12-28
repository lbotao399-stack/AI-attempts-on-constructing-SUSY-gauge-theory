import XuGap.ActualNativeScalarUCP
import XuGap.ActualNativeDensity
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
theorem nativeTestColumn_actualLowApprox (P : 𝓢(Momentum,ℂ) → ℝ)
    (hP : Continuous P) (hP0 : P 0=0)
    (hB : ∀ f l i, ‖(B f).data l 2 i‖≤P f)
    (hTransfer : ∀ (f : 𝓢(Momentum,ℂ)) (K : Set ℝ), IsCompact K →
      Function.support (𝓕 ⇑f) ⊆ actualTimeProjection ⁻¹' K →
      ∃ R : ℕ, ∀ l i, S.cut (e i*R)*(B f).data l 2 i=(B f).data l 2 i)
    (p : 𝓢(Momentum,ℂ) → ℕ)
    (hRows : ∀ f : 𝓢(Momentum,ℂ), ∀ N : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ j k i,
      ‖nativeWindowData S e (B f) j k i‖ ≤ C*(1+(j:ℝ)+k)^(p f)/(1+|(j:ℝ)-k|)^N)
    (x : (actualJointSpectrum U S e he hp).resolution.smooth)
    (hx : (actualJointSpectrum U S e he hp).cut 1 x=(x:Hilbert U S e he))
    (r : ℝ) (hr : 0<r) (g : 𝓢(Momentum,ℂ)) (ε : ℝ) (hε : 0<ε) :
    ∃ f : 𝓢(Momentum,ℂ), f ∈ actualTimeTests 0 (4*r) ⊓ actualSpatialTests 0 (2*r) ∧
      ‖(nativeFieldAct U S e he hp (B g) (p g) (hRows g) x:Hilbert U S e he)-
        nativeFieldAct U S e he hp (B f) (p f) (hRows f) x‖<ε := by
  apply nativeTestColumn_low_approx U S e he B ha hs hp p hRows x hx
    (actualTimeTests 0 (4*r) ⊓ actualSpatialTests 0 (2*r)) ⊥
  · intro f hf l i
    have hf0 : f=0 := hf
    rw [hf0]
    simpa using hs 0 f l 2 i
  · intro y hy _
    exact nativeTestColumn_actualScalarUCP U S e he hp B ha hs hCov x y hx P hP hP0 hB hTransfer r hr hy
  · exact hε

#print axioms XuGap.ActualUltraPreHilbert.nativeTestColumn_actualLowApprox
end ActualUltraPreHilbert
end XuGap
