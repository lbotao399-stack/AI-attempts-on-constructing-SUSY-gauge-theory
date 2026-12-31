import ChargeLimit.WardDescent
import ChargeLimit.Resolution

/-! Averaging the compact equations recovers the original Ward data.
No uniformity of sector charge limits is assumed. The cofinal cutoff
in each local equation is fixed geometrically before taking a mean. -/
noncomputable section
open Paper Filter MeasureTheory
namespace ChargeLimit.Physical
open CoreDomain
variable {S : Type} [MeasurableSpace S] {P : Measure S} {R : S → QuantumTheory}
  {T : QuantumTheory} {W : SectorBase T} {z y w : ℂ}

namespace Moment
variable [IsProbabilityMeasure P]

theorem Aggregate.of_charges (h : Aggregate P R T) (D : WordCore W)
    (hR : ∀ᵐ s ∂P, ∃ U : IsWightman (R s), WordDomain U)
    (ha : ∀ᵐ s ∂P, ∃ a : Supersymmetry (R s), a.z = z ∧ a.y = y ∧ a.w = w) :
    WardData (kinBase W) z y w := by
  have he : ∀ᵐ s ∂P, ∃ U : IsWightman (R s),
      w ≠ 0 ∧ Cells.trace (kin U) z y = 0 ∧ LocalEquations (R s) z y w := by
    filter_upwards [hR,ha] with s hd hs
    obtain ⟨U,hu⟩ := hd
    exact ⟨U,(insertion_iff hu).mp ((ward_iff hu).mpr hs)⟩
  obtain ⟨_,_,hw,_⟩ := he.exists
  refine (insertion_iff D).mpr ⟨hw,?_,?_⟩
  · apply ((h 6).trace (kinBase W) (hR.mono fun _ ⟨U,_⟩ => U) z y).mpr
    exact he.mono fun _ ⟨U,_,ht,_⟩ => ⟨U,ht⟩
  intro n f hf s
  exact h.zero D (operator_form n (supported.compact hf) z y w 1 s).degree
    (he.mono fun _ ⟨_,_,_,hh⟩ => hh n f hf s)

theorem Aggregate.charges_iff (h : Aggregate P R T) (W : SectorBase T)
    (hR : ∀ᵐ s ∂P, ∃ U : IsWightman (R s), WordDomain U) (z y w : ℂ) :
    WardData (kinBase W) z y w ↔
      ∀ᵐ s ∂P, ∃ a : Supersymmetry (R s), a.z = z ∧ a.y = y ∧ a.w = w := by
  refine ⟨(h 6).charges W hR,fun ha => ?_⟩
  have hc : Aggregate P R (model (kinBase W)) := fun n => (h n).restrict W
  exact (ward_data (kinBase W) (kinBase (prior (kinBase W) W)) z y w).mp
    (hc.of_charges (word_domain (kinBase W) W) hR ha)

end Moment

namespace OperatorLaw
variable {H : Unseparated T} (h : OperatorLaw H P R)
include h

theorem charges_iff (z y w : ℂ) :
    WardData H.V z y w ↔
      ∀ᵐ s ∂P, ∃ a : Supersymmetry (R s), a.z = z ∧ a.y = y ∧ a.w = w := by
  haveI := h.probability
  exact (Moment.aggregate_of_mean H.W h.valid h.words).charges_iff H.W
    (Eventually.of_forall fun s => ⟨h.valid s,h.core s⟩) z y w

theorem restriction_iff (z y w : ℂ) :
    (∃ a : Supersymmetry (model H.V), a.z = z ∧ a.y = y ∧ a.w = w) ↔
      ∀ᵐ s ∂P, ∃ a : Supersymmetry (R s), a.z = z ∧ a.y = y ∧ a.w = w :=
  (core_iff H.W z y w).symm.trans (h.charges_iff z y w)

theorem descend (a : Supersymmetry T) :
    ∀ᵐ s ∂P, ∃ b : Supersymmetry (R s), b.z = a.z ∧ b.y = a.y ∧ b.w = a.w :=
  (h.charges_iff a.z a.y a.w).mp (necessary H.W a)

end OperatorLaw
end ChargeLimit.Physical
