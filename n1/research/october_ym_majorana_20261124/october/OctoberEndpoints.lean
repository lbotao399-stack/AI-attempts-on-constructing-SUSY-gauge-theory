-- SPDX-License-Identifier: Apache-2.0
import OctoberFinal
import OctoberAcceptance
import OctoberConstruction

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace OctoberRecovery
open YangMills YM YM.Spec YM.Nonperturbative YM.OPE.Orbits YMReview.Acceptance Filter
open scoped Topology

/-- Start at the funded Wilson run. Retain the auxiliary inverse couplings on
    precisely the refinement used for the fields, contacts, and reviewed OPE. -/
theorem from_construction_run (g : GaugeGroup) (hg : g.IsSimple) (b : ℝ) (hb : 0 < b) :
    let C := (Independent.fundedRun (GaugeGroup.coreSimple hg) hb).family
    C.path.levels.clock.kernel.penalty = b ∧
      WilsonRegularity (wilsonFamily C) ∧ ∀ p : Extraction.Order,
      ∃ (q : Extraction.Order) (B : ℕ → ℝ) (S : Table C.book) (F : Final C (p.refine q) S)
        (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)
        (M : Contacts.Devices F.sector.derivatives),
        (∀ m, (p.refine q).limits (fun _ => True) (fun N k => C.path.β N k m) (B m)) ∧
        Tendsto (fun m => B m / C.S.scale m) atTop (𝓝 g.core.slopeConstant) ∧
        Accepted hg F ∧ M.basis = Q.port ∧ (hierarchy F Q).Properties (p.refine q).per ∧
        (hierarchy F Q).Contacts ∧ YMReview.OPE.CommonOPE (hierarchy F Q) ∧
        B 0 = C.path.levels.clock.bar ∧ StrictMono B ∧
        ∀ m n, m < n →
          |(B n - B m) / (C.S.scale n - C.S.scale m) - g.core.slopeConstant| ≤
            min (g.core.slopeConstant / 4) (((C.path.levels.clock.J (m+1) : ℝ)^2)⁻¹) := by
  let hG := GaugeGroup.coreSimple hg
  let R := Independent.fundedRun hG hb
  obtain ⟨T, W, penalty, funded, _⟩ := (source_run_selection hG hb).choose_spec
  have reg := regular R.family hg R.makes
  refine ⟨penalty, reg, fun p => ?_⟩
  obtain ⟨q, B, S, F, L, Q, M, X, limits, running, secants, ordered, uv, _, core,
    recon, ope, nested, trace, same, contacts, basis, thresholds, first, four⟩ :=
    analytic_at_order.{0,0} hG W funded p
  obtain ⟨props, fullContacts, common⟩ :=
    public_of_final hg F L Q M ordered core.reconstruction ope trace contacts
  have accepted := accepted_from_source_witness hg F reg ordered uv
    ⟨L, Q, M, X, props, fullContacts, core, recon,
      fun i => view_axioms _ (core.reconstruction.isTheory i), ope, nested, trace,
      same, contacts, basis, thresholds, first, four⟩
  exact ⟨q, B, S, F, Q, M, limits, running, accepted, same, props, fullContacts, common, secants⟩

theorem combined (g : GaugeGroup) (hg : g.IsSimple) (b : ℝ) (hb : 0 < b) :
    CombinedAcceptance g hg b := by
  let C := (Independent.fundedRun (GaugeGroup.coreSimple hg) hb).family
  obtain ⟨penalty, _, orders⟩ := from_construction_run g hg b hb
  refine ⟨C, penalty, fun p => ?_⟩
  obtain ⟨q, _, S, F, _, _, _, _, accepted, _⟩ := orders p
  exact ⟨q, S, F, accepted⟩

/-- Original public order, contacts and the explicit OPE radius on one T. -/
theorem public_with_contacts (g : GaugeGroup) (hg : g.IsSimple) :
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ T.Contacts ∧ YMReview.OPE.CommonOPE T := by
  let C := (Independent.fundedRun (GaugeGroup.coreSimple hg) (b := 1) zero_lt_one).family
  obtain ⟨_, reg, orders⟩ := from_construction_run g hg 1 zero_lt_one
  refine ⟨wilsonFamily C, reg, fun p hp => ?_⟩
  let requested : Extraction.Order := ⟨.full, ⟨p, hp⟩⟩
  obtain ⟨q, _, _, F, Q, _, _, _, _, _, props, contacts, common, _⟩ := orders requested
  exact ⟨q.per, q.per.monotone, hierarchy F Q, props, contacts, common⟩

theorem joint : JointExistence := by
  intro g hg
  obtain ⟨C, reg, orders⟩ := public_with_contacts g hg
  refine ⟨C, reg, fun p hp => ?_⟩
  obtain ⟨q, hq, T, props, _⟩ := orders p hp
  exact ⟨q, hq, T, props⟩

theorem ope (g : GaugeGroup) (hg : g.IsSimple) :
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ YMReview.OPE.CommonOPE T := by
  obtain ⟨C, reg, orders⟩ := public_with_contacts g hg
  refine ⟨C, reg, fun p hp => ?_⟩
  obtain ⟨q, hq, T, props, _, common⟩ := orders p hp
  exact ⟨q, hq, T, props, common⟩

end OctoberRecovery

#print axioms OctoberRecovery.from_construction_run
#print axioms OctoberRecovery.combined
#print axioms OctoberRecovery.joint
#print axioms OctoberRecovery.ope
