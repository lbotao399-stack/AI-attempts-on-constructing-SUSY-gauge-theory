import ChargeLimit.SelectedLaw
import ChargeLimit.DecodedLaw

/-! The same selected regulators handle the short-distance
observations and the Ward tests. The separated limit is applied
only once an ordered table has been obtained. -/
noncomputable section
open Paper Filter MeasureTheory
namespace ChargeLimit.Ordered
open Tubes

theorem SeparatedSD.congr {D E : Data} {g : Test} (h : SeparatedSD D g)
    (hg : Before g) (ha : ∀ k, Agrees D E k) : SeparatedSD E g := by
  obtain ⟨r,c,K,hp,hr,hc,h₂,h₄,hK⟩ := h
  refine ⟨r,c,K,hp,hr,hc,h₂.congr ?_,?_,hK⟩
  · intro n
    unfold pairAt Data.euclideanPair
    rw [ha _ pairLabels _ (scaled_order hg (hp n)).ordered2]
  filter_upwards [h₄,compact_gap (reflect_compact hg.compact)] with T ht hs
  refine ht.congr fun n => ?_
  unfold squareAt Data.reflectedSquare
  rw [ha _ squareLabels _ ((scaled_order hg (hp n)).ordered4 (hs.scale (hp n)))]

end ChargeLimit.Ordered

namespace ChargeLimit.Coordinates.Grid
open Physical Ordered GNS Tubes
variable {G : Grid} {D : Data} {σ : ℕ → Stage} {u : ℕ → Data}
    {d : ℕ → ℝ} {ζ : Stage → ℝ} {κ : ℝ} {B : TestFamily} {g : Test}

theorem Selected.construct (h : G.Selected σ D) (hr : Ordered.Regular D)
    (hm : LawTests D.moment) (hg : Before g) (hi : (∫ x, g x) ≠ 0) (he : SeparatedSD D g)
    (hw : Passes B (measurements B D)) : Paper.SuperYangMills := by
  obtain ⟨hl,ha⟩ := h.aggregate hr hm
  apply bounded_suffices B hl hg hi (he.congr hg (fun k l f hf => (ha k l f hf).symm))
  rw [measurements_eq B (fun k _ => ha k)]
  exact hw

theorem FixedPeriods.construct (h : G.FixedPeriods d ζ κ) (hb : G.Bounded)
    (hc : G.Comparisons u D) (hr : Ordered.Regular D) (hm : LawTests D.moment)
    (hg : Before g) (hi : (∫ x, g x) ≠ 0) (he : SeparatedSD D g)
    (hw : Passes B (measurements B D)) : Paper.SuperYangMills := by
  obtain ⟨σ,ht⟩ := select h.scaling hb hc.reaches
  exact ht.construct hr hm hg hi he hw

theorem FixedPeriods.charged (h : G.FixedPeriods d ζ κ) (hb : G.Bounded)
    (hc : G.Comparisons u D) (hr : Ordered.Regular D)
    (hm : LocalMoments D.moment) (hv : VacuumBounds D.moment)
    {z y w : ℂ} (hw : Ward.Counted B D.moment z y w)
    (hg : Before g) (hi : (∫ x, g x) ≠ 0) (he : SeparatedSD D g) :
    Paper.SuperYangMills := by
  obtain ⟨σ,ht⟩ := select h.scaling hb hc.reaches
  have hW := (Ward.counted_iff B hm).mp hw
  obtain ⟨hl,ha⟩ := ht.aggregate hr ⟨hW.spectral hm,hv⟩
  have hu := (agrees_iff hl.regular hr).mp ha
  have hw' := (ward_table B (L:=(G.curve σ).full) (z:=z) (y:=y) (w:=w)).mpr
    ⟨hl,hu.symm ▸ hW⟩
  exact hw'.construct hg hi (he.congr hg (fun k l f hf => (ha k l f hf).symm))

end ChargeLimit.Coordinates.Grid
