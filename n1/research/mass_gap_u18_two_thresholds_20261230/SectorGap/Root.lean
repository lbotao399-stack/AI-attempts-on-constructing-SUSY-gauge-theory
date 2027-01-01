import GapOfTheory
import SectorGap.Realization
import SectorGap.Transfer

/-!
# A conditional, selection-preserving application

The physical threshold is common to the whole Hilbert space of one
vacuum. The choice of a vacuum, the condensate and the interaction test
refer to this very sector of this very lattice limit.
-/

open GoT LatticeGap

namespace SectorGap

theorem usual (p : Theory → Prop) : Supply p p :=
  fun T h a => ⟨gapOfTheory T h,a⟩

/-- A selection can also be obtained directly from the individual bounds
in the leaf decomposition. -/
theorem signed_of_selection (P : Programme) {p q : Theory → Prop} (prove : Supply p q)
    (c2 : Disintegration) (c3 : SectorExpansion) (c4 : SectorContinuation)
    (has : Nonempty (Selection P.R)) (tie : P.Tie) (null : P.NullFields)
    (fields : P.FieldOperators) (e0 : P.VacuumEnergyZero) (loc : P.GradedLocality)
    (lor : P.LorentzRestored) (susy : P.Supercharges) (mult : P.CurrentMultiplet)
    (anom : P.AnomalyNonzero) (stress : P.StressTranslates) (curl : P.Curl)
    (rotc : P.RotationsOnCohomology) (exp : P.Expansion) (ring : P.Ring)
    (xi : P.XiNonzero) (all : P.FieldsInSectors) (extra : P.AlmostEverySector p) :
    (∃ s, SignedLimit P s q) ∧ ∀ s, SignedLimit P s q := by
  have every (s : Selection P.R) : SignedLimit P s q :=
    fixed prove P s c2 c3 c4 tie null
      ⟨(fields s).1, (lor s (e0 s)).1, (susy s (e0 s)).1, mult s (e0 s), anom s (e0 s),
        curl s (e0 s), rotc s (e0 s)⟩
      ⟨(fields s).2, loc s (e0 s), (lor s (e0 s)).2, (susy s (e0 s)).2, stress s (e0 s)⟩
      (e0 s) exp ring xi all (extra s (e0 s))
  obtain ⟨s⟩ := has
  exact ⟨⟨s, every s⟩, every⟩

/-- C1 (compactness), U02 (the finite normalization) and the scalar-square
implication are applied from the pinned proofs. Twenty inputs remain, in
addition to the programme data and any extra property p. -/
theorem signed_of_nodes (P : Programme) (p : Theory → Prop)
    (c2 : Disintegration) (c3 : SectorExpansion) (c4 : SectorContinuation)
    (u04 : P.UniformBounds) (tie : P.Tie) (null : P.NullFields)
    (fields : P.FieldOperators) (e0 : P.VacuumEnergyZero) (loc : P.GradedLocality)
    (lor : P.LorentzRestored) (susy : P.Supercharges) (mult : P.CurrentMultiplet)
    (anom : P.AnomalyNonzero) (stress : P.StressTranslates) (curl : P.Curl)
    (rotc : P.RotationsOnCohomology) (exp : P.Expansion) (ring : P.Ring)
    (xi : P.XiNonzero) (all : P.FieldsInSectors) (extra : P.AlmostEverySector p) :
    (∃ s, SignedLimit P s p) ∧ ∀ s, SignedLimit P s p := by
  exact signed_of_selection P (usual p) c2 c3 c4 (LatticeDag.compactness P.tr P.R u04) tie null
    fields e0 loc lor susy mult anom stress curl rotc exp ring xi all extra

/-- All the premises are visible, including the unresolved two-point
running and the separated raw moment bounds. -/
theorem signed_nonfree (P : Programme)
    (c2 : Disintegration) (c3 : SectorExpansion) (c4 : SectorContinuation)
    (u04 : P.UniformBounds) (tie : P.Tie) (null : P.NullFields)
    (fields : P.FieldOperators) (e0 : P.VacuumEnergyZero) (loc : P.GradedLocality)
    (lor : P.LorentzRestored) (susy : P.Supercharges) (mult : P.CurrentMultiplet)
    (anom : P.AnomalyNonzero) (stress : P.StressTranslates) (curl : P.Curl)
    (rotc : P.RotationsOnCohomology) (exp : P.Expansion) (ring : P.Ring)
    (xi : P.XiNonzero) (all : P.FieldsInSectors)
    (running : P.RunningSectors) (words : SeparatedWords P) :
    (∃ s, SignedLimit P s Nonfree) ∧ ∀ s, SignedLimit P s Nonfree := by
  have four := cumulantSectors P c4 tie fields loc lor susy stress words
  exact signed_of_nodes P Nonfree c2 c3 c4 u04 tie null fields e0 loc lor susy mult anom stress
    curl rotc exp ring xi all (Programme.nonfreeSectors P running four)

theorem SignedLimit.nonfree {P : Programme} {s : Selection P.R} (h : SignedLimit P s Nonfree) :
    FinalNonfree := by
  obtain ⟨tr, R, v, lim, _, _, _, full, _, _, sec⟩ := h.selected
  exact ⟨tr, R, v, lim, full.mono fun l hl => ⟨(sec l hl).1.good, (sec l hl).2.2⟩⟩

end SectorGap

#print axioms SectorGap.signed_of_nodes
#print axioms SectorGap.signed_nonfree
#print axioms SectorGap.SignedLimit.nonfree
