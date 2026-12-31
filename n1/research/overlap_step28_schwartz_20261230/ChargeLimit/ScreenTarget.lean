import ChargeLimit.ScreenValue
import ChargeLimit.DecodedLaw

/-! Separate all-order reconstruction and the short-distance comparison from one nonnegative statistic using just orders two, three, four and six. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Screen
open Ordered Physical LatticeWard GNS
variable {L : Regulators} {B : TestFamily} {D E : Data}
variable {z y w : ℂ} {R : QuantumTheory} {m : Word → ℂ}
open Reconstruction (Patch Envelope envelope_iff envelope_of_spectral)
open Coordinates (Stage nested)
open Intrinsic (estimator finite finite_limit accessible accessible_eq accessible_momentum)
variable {A : ∀ k, Patch k}

open Tubes
open Reconstruction (Sampled decoded sampled_bounded)

def Pass (B : TestFamily) (A : ∀ k, Patch k) (L : Regulators) :=
  Sampled A L ∧ LawTests (decoded A L) ∧ 0 < value B A L

theorem pass_iff :
    Pass B A L ↔ BoundedLimit L ∧ 0 < value B A L := by
  rw [Pass,← and_assoc,sampled_bounded]

theorem Pass.charged (h : Pass B A L) : ∃ z y w, WardLimit B L z y w := by
  obtain ⟨hb,hv⟩ := pass_iff.mp h
  obtain ⟨_,_,hc⟩ := recovers hb hv
  exact ⟨_,_,_,hc⟩

variable {g : Test} (hg : Before g) (hi : (∫ x, g x) ≠ 0) (he : SeparatedSD L.table g)
include hg hi he

theorem criterion (B : TestFamily) (A : ∀ k, Patch k) :
    Pass B A L ↔ ∃ z y w, WardLimit B L z y w := by
  refine ⟨Pass.charged,?_⟩
  rintro ⟨_,_,_,h⟩
  have ha := h.separated hg hi he
  exact pass_iff.mpr ⟨Intrinsic.bounded ha,passes B A ha⟩

theorem Pass.construct (h : Pass B A L) : Paper.SuperYangMills := by
  obtain ⟨_,_,_,hw⟩ := h.charged
  exact hw.construct hg hi he

theorem independent (hb : BoundedLimit L) (B C : TestFamily) (A F : ∀ k, Patch k) :
    value B A L = value C F L := by
  by_cases h : ∃ z y w, WardLimit B L z y w
  · obtain ⟨_,_,_,h⟩ := h
    have ha := h.separated hg hi he
    exact (evaluate B A ha).trans (evaluate C F ha).symm
  have hn (U : TestFamily) (V : ∀ k, Patch k) : value U V L = 0 := by
    apply le_antisymm _ nonnegative
    apply le_of_not_gt
    intro hv
    obtain ⟨_,_,_,hc⟩ := Pass.charged (pass_iff.mpr ⟨hb,hv⟩)
    exact h ⟨_,_,_,Intrinsic.ward_of_law (hc.separated hg hi he) B⟩
  rw [hn,hn]

theorem Pass.full (h : Pass B A L) (C : TestFamily) (F : ∀ k, Patch k) :
    let p := (Intrinsic.canonical C L.table).triple
    Tendsto (fit C F L) nested (𝓝 p) ∧ Tendsto (reading C F L) nested (𝓝 0) := by
  obtain ⟨_,_,_,hw⟩ := h.charged
  have ha := hw.separated hg hi he
  exact ⟨Intrinsic.estimate_canonical C (F 2) (F 3) ha,(limits C F ha).2⟩

end ChargeLimit.Screen
