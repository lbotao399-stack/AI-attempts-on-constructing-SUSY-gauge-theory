import CombinedAcceptance
import OPECheck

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

end YMReview.Acceptance

#print axioms YMReview.Acceptance.accepted_with_common_ope
