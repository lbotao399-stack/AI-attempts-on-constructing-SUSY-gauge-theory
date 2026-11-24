-- SPDX-License-Identifier: Apache-2.0
import CommonWitness
import SU2Dimension

set_option autoImplicit false
noncomputable section
namespace YMReview.Acceptance
open YM YM.Table Filter
open scoped Topology

/-- Read the numerical trace limit from the very same accepted witness. -/
theorem accepted_su2_trace_nine {C : Family YangMills.su2.core}
    {o : Extraction.Order} {S : Table C.book} (F : Spec.Final C o S)
    (h : Accepted YangMills.su2Simple F) :
    Tendsto (fun x : SpaceTime => YMAFBridge.K₂ F x * ‖x‖ ^ 8 * uvLog 1 x ^ 2)
      (𝓝[≠] 0) (𝓝 (9 / Real.pi ^ 4)) :=
  YM.OctoberReview.su2_trace_limit_of_color h.trace_uv.leading

/-- One Wilson family, one accepted final table, and one reader for the public
    hierarchy, contacts, OPE and numerical centered-trace coefficient. -/
theorem su2_common_ope_and_trace_nine (b : ℝ) (hb : 0 < b) :
    ∃ C : Family YangMills.su2.core, C.path.levels.clock.kernel.penalty = b ∧
      ∀ p : Extraction.Order, ∃ (q : Extraction.Order) (S : Table C.book)
        (F : Spec.Final C (p.refine q) S),
        Accepted YangMills.su2Simple F ∧
        ∃ Q : YM.OPE.Orbits.Reader F.sector.derivatives F.sector.turns F.room.kernel.spin,
          (YangMills.hierarchy F Q).Properties (p.refine q).per ∧
          (YangMills.hierarchy F Q).Contacts ∧
          YMReview.OPE.CommonOPE (YangMills.hierarchy F Q) ∧
          Tendsto (fun x : SpaceTime => YMAFBridge.K₂ F x * ‖x‖ ^ 8 * uvLog 1 x ^ 2)
            (𝓝[≠] 0) (𝓝 (9 / Real.pi ^ 4)) := by
  obtain ⟨C, penalty, orders⟩ :=
    accepted_with_common_ope YangMills.su2 YangMills.su2Simple b hb
  refine ⟨C, penalty, fun p => ?_⟩
  obtain ⟨q, S, F, accepted, Q, properties, contacts, common⟩ := orders p
  exact ⟨q, S, F, accepted, Q, properties, contacts, common, accepted_su2_trace_nine F accepted⟩

end YMReview.Acceptance

#print axioms YMReview.Acceptance.accepted_su2_trace_nine
#print axioms YMReview.Acceptance.su2_common_ope_and_trace_nine
