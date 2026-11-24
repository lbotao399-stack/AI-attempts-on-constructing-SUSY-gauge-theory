import CombinedAcceptance
import OPECheck
import ConcreteSU2

/- The October original and both review targets at yang-mills-group/YM
   b379615f559643d30b49fb2e05e1efb83d755fc8 supply all imports. -/

set_option autoImplicit false
noncomputable section

namespace YMReview.Acceptance
open YM YM.Table

/-- Choose the OPE reader from the same accepted table, phase, and refinement. -/
theorem accepted_with_common_ope
    (g : YangMills.GaugeGroup) (hg : g.IsSimple) (b : ℝ) (hb : 0 < b) :
    ∃ C : Family g.core, C.path.levels.clock.kernel.penalty = b ∧
      ∀ p : Extraction.Order, ∃ (q : Extraction.Order) (S : Table C.book)
        (F : Spec.Final C (p.refine q) S),
        Accepted hg F ∧
        ∃ Q : YM.OPE.Orbits.Reader F.sector.derivatives F.sector.turns F.room.kernel.spin,
          (YangMills.hierarchy F Q).Properties (p.refine q).per ∧
          (YangMills.hierarchy F Q).Contacts ∧
          YMReview.OPE.CommonOPE (YangMills.hierarchy F Q) := by
  obtain ⟨C, penalty, orders⟩ := combined_acceptance g hg b hb
  refine ⟨C, penalty, fun p => ?_⟩
  obtain ⟨q, S, F, accepted⟩ := orders p
  obtain ⟨_, Q, _, _, properties, contacts, _⟩ := accepted.source
  exact ⟨q, S, F, accepted, Q, properties, contacts, YMReview.OPE.from_source properties.ope⟩

/-- Recover the public SU(2) conclusion, its contact prescription and the explicit
    OPE radius for one Wilson family, with the same limit for all three clauses. -/
theorem su2_wilson_contacts_and_ope :
    ∃ C : YangMills.WilsonFamily YangMills.su2, YangMills.WilsonRegularity C ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ T : YangMills.Hierarchy C, T.Properties (p ∘ q) ∧ T.Contacts ∧
          YMReview.OPE.CommonOPE T := by
  obtain ⟨C, _, orders⟩ :=
    accepted_with_common_ope YangMills.su2 YangMills.su2Simple 1 zero_lt_one
  let first : Extraction.Order := ⟨.full, .full⟩
  obtain ⟨_, _, _, firstAccepted, _⟩ := orders first
  refine ⟨YangMills.wilsonFamily C, firstAccepted.lattice.regular, fun p hp => ?_⟩
  let a : Extraction.Order := ⟨.full, ⟨p, hp⟩⟩
  obtain ⟨q, _, F, _, Q, properties, contacts, common⟩ := orders a
  exact ⟨q.per, q.per.monotone, YangMills.hierarchy F Q, properties, contacts, common⟩

end YMReview.Acceptance

#print axioms YMReview.Acceptance.accepted_with_common_ope
#print axioms YMReview.Acceptance.su2_wilson_contacts_and_ope
