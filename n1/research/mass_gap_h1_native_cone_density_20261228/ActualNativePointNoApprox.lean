import XuGap.ActualNativeConeApproxFrom13
import XuGap.ActualNativePointContradiction
noncomputable section
open Set MeasureTheory Filter Topology
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0≤e n)
    (hp : ∀ i, 0<e i)
variable (B : 𝓢(Momentum,ℂ) → NativeCutBlocks S e)
variable (ha : ∀ f g l m i, (B (f+g)).data l m i=(B f).data l m i+(B g).data l m i)
variable (hs : ∀ (c : ℂ) f l m i, (B (c • f)).data l m i=c • (B f).data l m i)
variable (hCov : ∀ z f l m i, (B (actualShift z f)).data l m i*S.U ((e i)⁻¹ • z)=
    S.U ((e i)⁻¹ • z)*(B f).data l m i)
variable (G : Superalgebra (actualJointSpectrum U S e he hp).resolution.smooth)
    (grade : Grading (actualJointSpectrum U S e he hp).resolution.smooth)
variable (p : EnergyCut (G.P 0) (actualJointSpectrum U S e he hp).cut)

include ha hs hCov in
theorem actualNativePoint_noApproxPremise
    (P : 𝓢(Momentum,ℂ) → ℝ) (hP : Continuous P) (hP0 : P 0=0) (hPnonneg : ∀ f, 0≤P f)
    (m : ℕ)
    (hCost : ∀ f j i, ‖nativeWindowData S e (B f) j 0 i‖≤P f*(1+(j:ℝ))^m/(1+|(j:ℝ)|)^(m+2))
    (hWindow : ∀ (f : 𝓢(Momentum,ℂ)) (K : Set ℝ), IsCompact K →
      Function.support (𝓕 ⇑f) ⊆ actualTimeProjection ⁻¹' K →
      ∃ J : ℕ, ∀ j≥J+1, ∀ i, nativeWindowData S e (B f) j 0 i=0)
    (d : 𝓢(Momentum,ℂ) → ℕ)
    (hRows : ∀ f : 𝓢(Momentum,ℂ), ∀ N : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ j k i,
      ‖nativeWindowData S e (B f) j k i‖≤C*(1+(j:ℝ)+k)^(d f)/(1+|(j:ℝ)-k|)^N)
    (w : WardCore G grade) (K : ℝ) (hk : 0≤K) (f : ShortSeed (1/16))
    (h : Momentum → ℝ) (hp' : ∀ x, 0≤h x) (hc : Continuous h) (hi : Integrable h)
    (h0 : 0<h 0) (hm : (∫ x,h x)=1)
    (g : 𝓢(Momentum,ℂ)) (u v : ActualUltraPreHilbert U S e he) (c : ℝ)
    (hc' : 0<c)
    (hw : ∀ᶠ i in (U : Filter ℕ), c≤(⟪u.seq.val i,(B g).data 1 1 i (v.seq.val i)⟫_ℂ).re)
    (hLocal : ∀ a : 𝓢(Momentum,ℂ), ∀ η : ℝ, 0<η → η≤1 →
      tsupport ⇑a ⊆ {x : Momentum | |actualTimeProjection x|+‖actualSpaceProjection x‖<η} →
      ∃ L : OriginalLocalPair S e he,
        L.act U S e he hp=nativeFieldAct U S e he hp (B a) (d a) (hRows a) ∧
        L.sourceAverage U S e he h η ∧
        ∀ t : ℝ, 0<t → ∃ A : LocalReading G grade η K,
          A.op=(actualJointSpectrum U S e he hp).average η ((L.graph U S e he hp).effect t) f.f ∧
          ∃ (he0 : 0 < (1:ℝ)) (hr : 0<η),
            Nonempty (MeasurementOrbit grade p he0 hr 24 K ((actualJointSpectrum U S e he hp).moving A.op 1 η))) :
    False := by
  apply actualNativePoint_contradiction U S e he hp G grade p (B g) (d g) (hRows g) w hk f h hp' hc hi h0 hm u v c hc' hw
  intro x hx η ε hη hη' hε
  obtain ⟨a,haS,haErr⟩ := nativeTestColumn_actualConeApprox_from13 U S e he hp B ha hs hCov
    P hP hP0 hPnonneg m hCost hWindow d hRows x hx η hη g ε hε
  obtain ⟨L,hEq,hSource,hR⟩ := hLocal a η hη hη' haS
  refine ⟨L,?_,hSource,hR⟩
  rw [hEq]
  exact haErr.le

#print axioms XuGap.ActualUltraPreHilbert.actualNativePoint_noApproxPremise
end ActualUltraPreHilbert
end XuGap
