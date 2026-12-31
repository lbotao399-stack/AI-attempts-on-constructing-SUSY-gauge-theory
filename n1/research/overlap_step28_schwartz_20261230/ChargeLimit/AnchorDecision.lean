import ChargeLimit.AnchorAverage
import ChargeLimit.AnchorTarget
import ChargeLimit.OneFieldDecision

/-! A fixed set of three anchors permits fresh, arbitrarily large guesses at every accuracy, lattice stage and extra entry. No finite search pool, coefficient bound or spectral input appears. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

open Reconstruction (Patch Sampled decoded sampled_regular sampled_bounded)
open Coordinates (nested)
open Tubes
variable {L : Regulators} {A : ∀ k, Patch k} {g : Test} {B : TestFamily}

def Pass (B : TestFamily) (A : ∀ k, Patch k) (L : Regulators) :=
  Sampled A L ∧ LocalMoments (decoded A L) ∧ VacuumBounds (decoded A L) ∧
    Four B (decoded A L) nested (Screen.panel A L)

lemma screening (h : Pass B A L) : OneField.Screened B A L := by
  obtain ⟨hs,hl,hb,p,hp,ht⟩ := h
  refine ⟨hs,hl,hb,(OneField.search_iff B hs).mpr ?_⟩
  rw [hs.decoded_eq] at hl hp
  obtain ⟨u,hu⟩ := p.solution hl hp (OneField.panel_limit hs) ht
  have ha : Approx B L.table.moment := approx_of_zero (z:=u 0) (y:=u 1) (w:=u 2) hu
  exact ha.congr (fun b hv => (Screen.clip_eq _ b hv).symm)

variable (hg : Before g) (hi : (∫ x, g x) ≠ 0) (he : SeparatedSD L.table g)
include hg hi he

theorem decision (B : TestFamily) (A : ∀ k, Patch k) :
    Pass B A L ↔ ∃ z y w, WardLimit B L z y w := by
  refine ⟨fun h => (OneField.decision hg hi he B A).mp (screening h),?_⟩
  rintro ⟨z,y,w,h⟩
  obtain ⟨p,hp⟩ := law_signal h hg hi he
  obtain ⟨hb,ht⟩ := (ward_table B).mp h
  obtain ⟨hs,hm,hv⟩ := (sampled_bounded A).mpr hb
  refine ⟨hs,⟨hm.fields,hm.invariant⟩,hv,p,hs.decoded_eq.symm ▸ hp,?_⟩
  have hl : LocalMoments L.table.moment := ⟨hb.tests.1.fields,hb.tests.1.invariant⟩
  have ha := (finite_iff hl B).mpr ht
  exact p.trials_of_zero (u:=![z,y,w]) (OneField.panel_limit hs) (all_iff.mpr ha).2

theorem Pass.construct (h : Pass B A L) : Paper.SuperYangMills :=
  (screening h).construct hg hi he

theorem equivalent (B : TestFamily) (A : ∀ k, Patch k) :
    Pass B A L ↔ OneField.Screened B A L := by
  rw [decision hg hi he,OneField.decision hg hi he]

end ChargeLimit.Stability
