import ChargeLimit.LawBounds

/-! Characterization of bounded sector laws, including non-atomic
laws. The scalar tests use only the aggregate, with no prescribed
list of sectors or multiplicity bound. -/
noncomputable section
open Paper MeasureTheory Filter
namespace ChargeLimit.GNS
open Physical

def BoundedLaw (m : Word → ℂ) : Prop :=
  ∃ (S : Type) (_ : MeasurableSpace S) (P : Measure S) (M : S → Word → ℂ),
    IsProbabilityMeasure P ∧ WordBounds P M ∧ WordMean P M m ∧
      (∀ᵐ s ∂P, MomentAxioms (M s))

def LawTests (m : Word → ℂ) : Prop :=
  SpectralMoments m ∧ VacuumBounds m ∧ ShearTest m

variable {m : Word → ℂ}

theorem CompactLaw.bounded (h : CompactLaw m) : BoundedLaw m := by
  obtain ⟨S,_,_,_,_,_,P,M,hp,hc,hm,ha⟩ := h
  refine ⟨S,inferInstance,P,M,hp,?_,hm,ha⟩
  intro w
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hc w).continuousOn
  exact ⟨max 0 C,le_max_left _ _,Eventually.of_forall fun s =>
    (hC s (Set.mem_univ _)).trans (le_max_right _ _)⟩

theorem BoundedLaw.tests (h : BoundedLaw m) : LawTests m := by
  obtain ⟨S,_,P,M,hp,hb,hm,ha⟩ := h
  haveI := hp
  exact ⟨hm.spectral (ha.mono fun _ g => g.toSpectralMoments),hm.bounds ha hb,hm.shear ha⟩

theorem compact_law_iff : CompactLaw m ↔ LawTests m :=
  ⟨fun h => h.bounded.tests,fun h => h.1.disintegrate h.2.1 h.2.2⟩

theorem bounded_law_iff : BoundedLaw m ↔ LawTests m :=
  ⟨BoundedLaw.tests,fun h => (compact_law_iff.mpr h).bounded⟩

end ChargeLimit.GNS
