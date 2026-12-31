import ChargeLimit.MeanWard
import ChargeLimit.LawLimit
import ChargeLimit.EuclideanConstruction

/-! Construction from one signed table, with no multiplicity bound
and no supplied vacuum law. The pair estimates are only used to
establish running and prevent a degenerate normalization of the fit. -/
noncomputable section
open Paper MeasureTheory Filter
namespace ChargeLimit.Ordered
open Physical GNS Tubes
variable (B : TestFamily) {S : Type} [MeasurableSpace S] {P : Measure S}
  {D : S → Data} {L : Regulators} {g : Test} {b : ℝ}

theorem SignedLimits.mean_construction (h : SignedLimits L P D)
    (hs : ∀ᵐ s ∂P, RunningData (D s)) (hi : WordIntegrable P D)
    (hp : Passes B (measurements B L.table)) : Paper.SuperYangMills := by
  haveI := h.probability
  have hw := hs.mono fun _ => And.left
  obtain ⟨hr,hm⟩ := h.integrable_mean hw hi
  obtain ⟨T,hT,ht⟩ := h.models hw
  have hn : ∀ᵐ s ∂P, ∃ W : IsWightman (T s), Connected (kin W) := by
    filter_upwards [hT,ht,hs] with s W ha hu
    have hx := hu.2.1
    rw [moment_of_agrees W ha] at hx
    exact ⟨W,hx⟩
  obtain ⟨M,hM,hR⟩ := ht.represents hm hT hr 6
  obtain ⟨x,hx⟩ := B.mean_two hM hn ((passes_iff B hR).mp hp)
  refine h.running_construct B hs (integral_eq_zero_of_ae ?_)
  filter_upwards [hx,ht,hs] with s he hu hv
  obtain ⟨W,hw'⟩ := he
  exact score_of_ward B W hu hv.2 hw'

theorem BoundedLimit.euclidean (h : BoundedLimit L)
    (hg : Before g) (hi : (∫ x, g x) ≠ 0) (hb : b < 8)
    (he : EuclideanEstimates L.table g b)
    (hz : Passes B (measurements B L.table)) : Paper.SuperYangMills := by
  obtain ⟨S,_,P,D,hl,_,hs,hm⟩ := h.law
  exact hl.mean_construction B (hl.running_euclidean hs hg hi hb he)
    (fun w => (hm w).integrable) hz

theorem BoundedLimit.pair (h : BoundedLimit L)
    (hg : HasCompactSupport (⇑g)) (hi : (∫ x, g x) ≠ 0) (hb : b < 8)
    (he : PairEstimates L.table g b)
    (hz : Passes B (measurements B L.table)) : Paper.SuperYangMills := by
  obtain ⟨S,_,P,D,hl,_,hs,hm⟩ := h.law
  have ha : MeanAt P (fun s => (D s).moment) L.table.compactNumber 4 := by
    intro w hw _
    have ht := h.tests.1
    have hd := h.regular.decode ⟨ht.fields,ht.invariant⟩ (Input.ofWord hw)
    rw [Data.compact_eq _ hw,hd.eq,Input.ofWord_word]
    exact hm w
  exact hl.mean_construction B (hl.running_of_pair hs ha hg hi hb he)
    (fun w => (hm w).integrable) hz

theorem bounded_suffices (h : BoundedLimit L) (hg : Before g) (hi : (∫ x, g x) ≠ 0)
    (he : SeparatedSD L.table g) (hz : Passes B (measurements B L.table)) :
    Paper.SuperYangMills :=
  h.euclidean B hg hi (by norm_num) (he.estimates hg.compact) hz

end ChargeLimit.Ordered
