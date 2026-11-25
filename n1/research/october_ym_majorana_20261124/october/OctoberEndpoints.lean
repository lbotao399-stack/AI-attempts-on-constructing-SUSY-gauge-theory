-- SPDX-License-Identifier: Apache-2.0
import OctoberFinal
import OctoberRunningSecants
import CombinedAcceptance
import YM.Nonperturbative.Continuum

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace OctoberRecovery
open YangMills YM YM.Spec YM.Nonperturbative YM.OPE.Orbits YMReview.Acceptance Filter
open scoped Topology

private theorem wightman_of_realization {G : Gauge} {C : Family G} {S : Table C.book}
    {A : Boundary.Wightman S} {W : Boundary.Surface S} {V : S.Rotation} {h : S.RealSpin}
    (H : A.Realizes (W := W) V h) : Headline.WightmanAxioms A W where
  norm := H.total.norm
  dense := H.total.everywhere
  cyclic := H.total.cyclic
  tempered := H.total.temperate
  adjoints := H.adj
  moments := H.meets
  positive := A.operators.sees W H.meets A.J H.adj
  localFields := H.localPairs
  symmetries := H.covariance
  strong := A.action.strong
  spectral := H.spectral
  forward := H.forward
  unique := H.unique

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
  obtain ⟨T, W, penalty, funded, _⟩ := (Independent.constructionRun hG hb).choose_spec
  have reg := regular R.family hg R.makes
  refine ⟨penalty, reg, fun p => ?_⟩
  obtain ⟨q, B, S, F, X, L, Q, limits, ordered, uv, first, phases, tests, services,
    foundation, nested, _, _⟩ := (R2IGoals.fromFunded.{0} W hG funded).refine p
  obtain ⟨M, same, contacts, basis, thresholds⟩ := contacts_on F Q services.toServices
  have core := Independent.Core.of_receipts.{0,0} hG F L Q phases tests services.toServices foundation
  have recon : Headline.Reconstruction F L :=
    ⟨F.realization.allWorld, F.realization.chosen, wightman_of_realization F.realization.qt,
      fun i => wightman_of_realization (phases.isTheory i), phases.at_boundary⟩
  have ope : Headline.SeparatedOPE F Q := by
    refine ⟨foundation.coefficients, ?_, core.joint⟩
    intro I J _ _ d e a b M η c ε hM hη hc hε D
    exact core.point a b hM hη hc hε D
  have trace : Headline.TraceExclusions.{0,0} F :=
    ⟨core.trace.centered, core.trace.identified, core.trace.shortDistance,
      core.trace.positive, core.trace.wick,
      fun n U hV hΩ hτ => core.trace.maxwell n U ⟨hV, hΩ, hτ⟩, core.trace.invariant⟩
  obtain ⟨props, fullContacts, common⟩ := public_of_final hg F L Q M ordered phases ope trace contacts
  have accepted := accepted_of_source hg F reg ordered uv
    ⟨L, Q, M, X, props, fullContacts, core, recon, fun i => view_axioms _ (phases.isTheory i),
      ope, ⟨nested.direct, nested.tested, nested.joint, nested.jointLaw⟩, trace,
      same, contacts, basis, thresholds, first, Pert.Position.four_on F X hG first⟩
  have running := PertExtension.Running.discrete (p.refine q) R.family R.makes
    (B := B) (fun m => Extraction.Order.along (limits m))
  rw [← PertExtension.Running.slope] at running
  have secants := extracted_secants R.family.path R.makes.wilson hG
    (RG.Shoot.Drifting.pay R.alloy.B.valid) (p.refine q) B limits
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
