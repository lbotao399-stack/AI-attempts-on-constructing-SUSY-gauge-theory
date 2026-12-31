import ChargeLimit.LatticeShort
import ChargeLimit.CountedSigned

/-! Subsequence construction. The two short-distance comparisons
survive any cofinal change in regulator index. No diagonal choice
linking the cutoff to separation or scale is required. -/
noncomputable section
open Paper Filter MeasureTheory
namespace ChargeLimit.Free
open Ordered Physical GNS

variable {r z : ℕ → ℝ} {L : Regulators} {g : Test} {φ : ℕ → ℕ}

theorem LatticeComparison.along (h : LatticeComparison L g r z)
    (hp : Tendsto φ atTop atTop) : LatticeComparison (L.along φ) g r z where
  pos := h.pos
  scale := h.scale
  two ε he := (h.two ε he).mono fun _ hs => hp.eventually hs
  four := h.four.mono fun _ hj ε he => (hj ε he).mono fun _ hs => hp.eventually hs

theorem LatticeShort.along (h : LatticeShort L) (hp : Tendsto φ atTop atTop) :
    LatticeShort (L.along φ) := by
  obtain ⟨g,r,z,hg,hz,hp'⟩ := h
  exact ⟨g,r,z,hg,hz,hp'.along hp⟩

def ClusterTests (B : TestFamily) (D : Data) : Prop :=
  Regular D ∧ SpectralMoments D.moment ∧ (∃ k, RankAtMost D.moment k) ∧ Passes B (measurements B D)

theorem construct_subsequence (B : TestFamily) (hs : L.Scaling) (hb : L.SampleBounds)
    (hp : LatticeShort L)
    (hc : ∀ φ : ℕ → ℕ, StrictMono φ → (L.along φ).Converges →
      ClusterTests B (L.along φ).table) : Paper.SuperYangMills := by
  obtain ⟨φ,hφ,h⟩ := hb.extract hs
  obtain ⟨hr,hm,⟨k,hk⟩,hw⟩ := hc φ hφ h
  exact construct B (k:=k) ⟨h,hr,hm,hk⟩ (hp.along hφ.tendsto_atTop) hw

theorem construct_samples (B : TestFamily) {S : Type} [MeasurableSpace S] {P : Measure S}
    {D : S → Data} (h : CountedSigned L P D) (hw : ∀ᵐ s ∂P, WightmanData (D s))
    (p : LatticeShort L) (hz : (∫ s, dataScore B (D s) ∂P) = 0) : Paper.SuperYangMills :=
  construct_mean B (h.signed (hw.mono fun _ hs => hs.regular.localLinear)) hw p hz

end ChargeLimit.Free
