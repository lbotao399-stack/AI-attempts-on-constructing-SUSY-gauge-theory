import ChargeLimit.OneFieldAttainment
import ChargeLimit.WardModels

/-! For a mixture one connected sector is enough to force the common response coefficient to be nonzero. Positivity transfers the countable vacuum tests to the component laws. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

open Tubes
variable {S : Type} [MeasurableSpace S] {P : Measure S} {M : S → Word → ℂ}
variable {L : Regulators} {g : Test}

theorem law_nonzero (hm : WordMean P M m)
    (hs : ∀ᵐ s ∂P, MomentAxioms (M s))
    (hc : ∃ᶠ s in ae P, ∃ f g, connected (M s) f g ≠ 0)
    (h : ∀ i, Ward.error B m z y w i [] = 0) : w ≠ 0 := by
  have hl : ∀ᵐ s ∂P, LocalMoments (M s) :=
    hs.mono fun _ ht => ⟨ht.fields,ht.invariant⟩
  have he : ∀ᵐ s ∂P, ∀ i, Ward.error B (M s) z y w i [] = 0 :=
    ae_all_iff.mpr fun i => (hm.square_zero hl _).mp (h i)
  obtain ⟨s,hu,hw,ht⟩ := (hc.and_eventually (hs.and he)).exists
  obtain ⟨T,W,hW⟩ := (wightman_moments_iff _).mp hw
  rw [← hW] at hu ht
  have hp := energy_of_spectrum B (base W) W.spectrum
  exact automatic B W hu ((hp.single (base W)).equations ht)

theorem recover (B : TestFamily) (hb : BoundedLimit L)
    (hg : Before g) (hi : (∫ x, g x) ≠ 0) (he : SeparatedSD L.table g)
    (h : Approx B (Screen.clip L.table.moment)) : ∃ z y w, WardLimit B L z y w := by
  have ht := hb.tests.1
  have hl : LocalMoments L.table.moment := ⟨ht.fields,ht.invariant⟩
  obtain ⟨z,y,w,hz⟩ := (unbounded_iff hl B).mp (h.congr (Screen.clip_eq _))
  obtain ⟨S,_,P,D,hs,_,hw,hm⟩ := hb.law
  haveI := hs.probability
  have hr := hs.running_euclidean hw hg hi (by norm_num) (he.estimates hg.compact)
  have hn : w ≠ 0 := law_nonzero (B:=B) (z:=z) (y:=y) hm
    (hw.mono fun _ t => moment_axioms t) (hr.mono fun _ t => t.2.1).frequently
    (fun i => Complex.ofReal_eq_zero.mp (hz (some (.inl i))))
  exact ⟨z,y,w,(ward_table B).mpr ⟨hb,(algebra_iff hl B).mp (all_iff.mp ⟨hn,hz⟩)⟩⟩

theorem common_approx (B : TestFamily) (hg : Before g) (hi : (∫ x, g x) ≠ 0)
    (he : SeparatedSD L.table g) : (∃ z y w, WardLimit B L z y w) ↔
      BoundedLimit L ∧ Approx B (Screen.clip L.table.moment) := by
  refine ⟨?_,fun h => recover B h.1 hg hi he h.2⟩
  rintro ⟨z,y,w,h⟩
  obtain ⟨hb,ht⟩ := (ward_table B).mp h
  exact ⟨hb,((finite_iff ⟨hb.tests.1.fields,hb.tests.1.invariant⟩ B).mpr ht).approx⟩

end ChargeLimit.OneField
