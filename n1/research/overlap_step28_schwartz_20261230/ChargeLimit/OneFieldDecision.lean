import ChargeLimit.OneFieldPanel
import ChargeLimit.OneFieldLaw

/-! The common-coefficient route from sampled, signed lattice data. Local moment identities, bounds on the vacuum compression, and the finite searches suffice before a spectral hypothesis. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

open Reconstruction (Patch Sampled decoded sampled_bounded)
open Tubes
variable {A : ∀ k, Patch k} {L : Regulators} {g : Test}

def Screened (B : TestFamily) (A : ∀ k, Patch k) (L : Regulators) : Prop :=
  Sampled A L ∧ LocalMoments (decoded A L) ∧ VacuumBounds (decoded A L) ∧ Search B A L

theorem screened_iff : Screened B A L ↔ BoundedLimit L ∧ Approx B (Screen.clip L.table.moment) := by
  constructor
  · rintro ⟨hs,hl,hv,hq⟩
    have ha := (search_iff B hs).mp hq
    rw [hs.decoded_eq] at hl hv
    have hp := (ha.congr (Screen.clip_eq _)).spectral hl
    have ht : LawTests (decoded A L) := hs.decoded_eq.symm ▸ (show LawTests L.table.moment from ⟨hp,hv⟩)
    exact ⟨(sampled_bounded A).mp ⟨hs,ht⟩,ha⟩
  rintro ⟨hb,ha⟩
  obtain ⟨hs,hp,hv⟩ := (sampled_bounded A).mpr hb
  exact ⟨hs,⟨hp.fields,hp.invariant⟩,hv,(search_iff B hs).mpr ha⟩

theorem patch_congr {C : ∀ k, Patch k} : Screened B A L ↔ Screened B C L := by
  rw [screened_iff,screened_iff]

variable (hg : Before g) (hi : (∫ x, g x) ≠ 0) (he : SeparatedSD L.table g)
include hg hi he

theorem decision (B : TestFamily) (A : ∀ k, Patch k) :
    Screened B A L ↔ ∃ z y w, WardLimit B L z y w := by
  rw [screened_iff,common_approx B hg hi he]

theorem Screened.construct (h : Screened B A L) : Paper.SuperYangMills := by
  obtain ⟨_,_,_,hw⟩ := (decision hg hi he B A).mp h
  exact hw.construct hg hi he

end ChargeLimit.OneField
