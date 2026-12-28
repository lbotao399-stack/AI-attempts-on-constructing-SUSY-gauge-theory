import XuGap.ActualScalarUniqueness
import XuGap.ActualNativeDirectionPropagation
import XuGap.ActualNativeTestContinuity
noncomputable section
open Set Filter Topology
open scoped SchwartzMap InnerProductSpace FourierTransform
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

include hCov in
theorem nativeTestColumn_actualScalarUCP (x y : Hilbert U S e he)
    (hx : (actualJointSpectrum U S e he hp).cut 1 x=x)
    (P : 𝓢(Momentum,ℂ) → ℝ) (hP : Continuous P) (hP0 : P 0=0)
    (hB : ∀ f l i, ‖(B f).data l 2 i‖≤P f)
    (hTransfer : ∀ (f : 𝓢(Momentum,ℂ)) (K : Set ℝ), IsCompact K →
      Function.support (𝓕 ⇑f) ⊆ actualTimeProjection ⁻¹' K →
      ∃ R : ℕ, ∀ l i, S.cut (e i*R)*(B f).data l 2 i=(B f).data l 2 i)
    (r : ℝ) (hr : 0<r)
    (hlocal : ∀ g∈actualTimeTests 0 (4*r) ⊓ actualSpatialTests 0 (2*r),
      ⟪y,nativeTestColumn U S e he B ha hs 2 x g⟫_ℂ=0) :
    ∀ f : 𝓢(Momentum,ℂ), ⟪y,nativeTestColumn U S e he B ha hs 2 x f⟫_ℂ=0 := by
  let col : 𝓢(Momentum,ℂ) →L[ℂ] Hilbert U S e he :=
    ⟨nativeTestColumn U S e he B ha hs 2 x,
      nativeTestColumn_continuous U S e he B ha hs 2 x P hP hP0 hB⟩
  let L : 𝓢(Momentum,ℂ) →L[ℂ] ℂ := (innerSL ℂ y).comp col
  have hL (f : 𝓢(Momentum,ℂ)) : L f=⟪y,nativeTestColumn U S e he B ha hs 2 x f⟫_ℂ := rfl
  have hzero := actualScalar_oneSidedUniqueness L r hr
    (fun g hg => by rw [hL]; exact hlocal g hg)
  have htime : ∀ g : 𝓢(Momentum,ℂ), (∀ t : ℝ, -(2*r)<t → t<2*r → L (actualTimeShift t g)=0) →
      ∀ t : ℝ, L (actualTimeShift t g)=0 := by
    intro g hz
    simp only [hL,actualTimeShift] at hz ⊢
    exact nativeTestColumn_timePropagation U S e he hp B ha hs actualShift hCov g x y hx (2*r) (by positivity) hz
  have hdir : ∀ n (g : 𝓢(Momentum,ℂ)),
      g∈actualFrequencyRange n →
      ∀ (w : Momentum) (δ : ℝ), 0<δ →
        (∀ t : ℝ, -δ<t → t<δ → L (actualTestShift (t • w) g)=0) →
        ∀ t : ℝ, L (actualTestShift (t • w) g)=0 := by
    intro n g hg w δ hδ hz
    obtain ⟨f,hf⟩ := hg
    change actualFrequencyCut actualTimeProjection n f=g at hf
    let b := actualScalarProjectionBump actualTimeProjection n
    have hb := actualScalarProjectionBump_compact actualTimeProjection n
    have hsup : Function.support (𝓕 ⇑g) ⊆ actualTimeProjection ⁻¹' tsupport b := by
      rw [← hf]
      exact (actualFrequencyMultiplier_support actualTimeProjection b _ hb f).trans (preimage_mono subset_closure)
    obtain ⟨R,hR⟩ := hTransfer g (tsupport b) hb hsup
    have hh (t : ℝ) : actualShift (t • splitPosition w) g = actualTestShift (t • w) g := by
      unfold actualShift
      rw [map_smul,actualJointVector_splitPosition]
    have hz' : ∀ t : ℝ, -δ<t → t<δ → ⟪y,nativeTestColumn U S e he B ha hs 2 x
        (actualShift (t • splitPosition w) g)⟫_ℂ=0 := by
      intro t ht ht'
      rw [hh,← hL]
      exact hz t ht ht'
    intro t
    rw [hL,← hh]
    exact nativeTestColumn_directionPropagation U S e he hp B ha hs actualShift hCov g (splitPosition w) R x y hx hR δ hδ hz' t
  intro f
  rw [← hL]
  exact hzero htime hdir f

#print axioms XuGap.ActualUltraPreHilbert.nativeTestColumn_actualScalarUCP
end ActualUltraPreHilbert
end XuGap
