-- SPDX-License-Identifier: Apache-2.0
import OctoberSelection
import OctoberRefinement
import OctoberRunningSecants
import YM.Nonperturbative.HeadlineSpec
import TraceBridge
import ContactBridge
import ContactSpec

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace OctoberRecovery
open YangMills YM YM.Spec YM.Nonperturbative YM.Nonperturbative.Headline YM.OPE.Orbits
open YM.PhysicalNext.Repeat.Legato YM.PhysicalNext.Repeat.Daisy.Charity.RG12
open Filter
open scoped Topology
universe u v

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

/-- Work on the supplied Wilson run, before choosing an observable or a volume subsequence.
    Both the coupling bound and the analytic conclusions refer to its actual field extraction. -/
theorem analytic_at_order {G : Gauge} (hG : G.Simple)
    {R : Run G} {T : Campaign R} {Δ : Decal G}
    (W : Campaign.Pillars R T) (paid : R2I.Funded Δ R T) (p : Extraction.Order) :
    let C := R.family
    ∃ (q : Extraction.Order) (B : ℕ → ℝ) (S : Table C.book)
      (F : Final C (p.refine q) S) (L : EveryPhase.Almanac F)
      (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)
      (M : Contacts.Devices F.sector.derivatives) (X : Climb.Scaling S),
      (∀ m, (p.refine q).limits (fun _ => True) (fun N k => C.path.β N k m) (B m)) ∧
      Tendsto (fun m => B m / C.S.scale m) atTop (𝓝 G.slopeConstant) ∧
      (B 0 = C.path.levels.clock.bar ∧ StrictMono B ∧
        ∀ m n, m < n →
          |(B n - B m) / (C.S.scale n - C.S.scale m) - G.slopeConstant| ≤
            min (G.slopeConstant / 4) (((C.path.levels.clock.J (m+1) : ℝ)^2)⁻¹)) ∧
      (Extraction.Order.mk Extraction.Sequence.full (p.refine q).per).Ordered C S ∧
      FullVolume.PositionsUV C Extraction.Sequence.full ∧
      Spec.Calibrated C ∧ Independent.Core.{u,v} hG F L Q ∧ Reconstruction F L ∧
      SeparatedOPE F Q ∧ NestedOPE F Q ∧
      TraceExclusions.{u,v} F ∧ M.basis = Q.port ∧ Contacts.Solstice.MultipleLight F M ∧
      Nonempty (Contacts.Transport.SystemBasis M) ∧ Nonempty (Contacts.Solstice.Thresholds M) ∧
      Pert.FirstExtension F X ∧ Pert.Position.FourMeters F X := by
  obtain ⟨g, B, _, w, S, F, X, L, Q, limits, ordered, uv, first, phases, tests, services,
    foundation, nested⟩ := funded_refinements.{u} W hG paid p
  let q := g.refine w
  let t := F.phase.transport
  let M : Contacts.Devices F.sector.derivatives :=
    ⟨Q.port, Q.spans, F.sector.turns, F.room.kernel, t.injection, t.rights, t.spots, t.motion,
      fun d => Classical.choice (MultipleContact.detector_exists d S)⟩
  have core : Independent.Core.{u,v} hG F L Q := {
    services := services.toServices
    reconstruction := phases
    trace := Integration.ManuscriptTraceTests.of_result F hG tests
    ope := foundation
    joint := by
      intro I J _ _ d e a b M η c ε hM hη hc hε D K _ B
      exact estimates_weighted (K := K) F Q services.toServices a b hM hη hc hε D B }
  have running := PertExtension.Running.discrete (p.refine q) R.family R.makes
    (B := B) (fun m => Extraction.Order.along (limits m))
  rw [← PertExtension.Running.slope] at running
  refine ⟨q, B, S, F, L, Q, M, X, limits, running,
    extracted_secants R.family.path R.makes.wilson hG (RG.Shoot.Drifting.pay R.alloy.B.valid)
      (p.refine q) B limits,
    ordered, uv, F.calibration, core, ?_, ?_, ?_, ?_, rfl, ?_,
    Contacts.Transport.real_basis M,
    ⟨(Contacts.Solstice.installs M (f := fun _ => 1) (fun _ => zero_lt_one)).choose⟩,
    first, Pert.Position.four_on F X hG first⟩
  · exact ⟨F.realization.allWorld, F.realization.chosen, wightman_of_realization F.realization.qt,
      fun i => wightman_of_realization (phases.isTheory i), phases.at_boundary⟩
  · refine ⟨foundation.coefficients, ?_, core.joint⟩
    intro I J _ _ d e a b M η c ε hM hη hc hε D
    exact core.point a b hM hη hc hε D
  · exact ⟨nested.direct, nested.tested, nested.joint, nested.jointLaw⟩
  · exact ⟨core.trace.centered, core.trace.identified, core.trace.shortDistance,
      core.trace.positive, core.trace.wick,
      fun n U hV hΩ hτ => core.trace.maxwell n U ⟨hV, hΩ, hτ⟩, core.trace.invariant⟩
  · exact Contacts.Solstice.provided F M rfl services.toServices

theorem analytic_existence (G : Gauge) (hG : G.Simple) (b : ℝ) (hb : 0 < b) :
    Headline.WilsonExistence.{u,v} G hG b := by
  obtain ⟨R, T, W, penalty, paid, _⟩ := source_run_selection hG hb
  refine ⟨R.family, penalty, R.makes, fun p => ?_⟩
  obtain ⟨q, _, S, F, L, Q, M, X, _, _, _, clauses⟩ := analytic_at_order.{u,v} hG W paid p
  exact ⟨q, S, F, L, Q, M, X, clauses⟩

theorem detailed_construction (g : GaugeGroup) (hg : g.IsSimple) (b : ℝ) (hb : 0 < b) :
    ∃ C : YM.Family g.core, C.path.levels.clock.kernel.penalty = b ∧ C.Makes ∧
      WilsonRegularity (wilsonFamily C) ∧
      ∀ p : Extraction.Order, ∃ (q : Extraction.Order) (S : Table C.book)
        (F : Final C (p.refine q) S) (L : EveryPhase.Almanac F)
        (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)
        (M : Contacts.Devices F.sector.derivatives) (X : Climb.Scaling S),
        (hierarchy F Q).Properties (p.refine q).per ∧ (hierarchy F Q).Contacts ∧
        (Extraction.Order.mk Extraction.Sequence.full (p.refine q).per).Ordered C S ∧
        FullVolume.PositionsUV C Extraction.Sequence.full ∧ Spec.Calibrated C ∧
        Independent.Core.{u,v} (GaugeGroup.coreSimple hg) F L Q ∧
        Headline.Reconstruction F L ∧
        (∀ i, (view (L.actors i)).Axioms) ∧
        Headline.SeparatedOPE F Q ∧ Headline.NestedOPE F Q ∧ Headline.TraceExclusions.{u,v} F ∧
        M.basis = Q.port ∧ Contacts.Solstice.MultipleLight F M ∧
        Nonempty (Contacts.Transport.SystemBasis M) ∧ Nonempty (Contacts.Solstice.Thresholds M) ∧
        Pert.FirstExtension F X ∧ Pert.Position.FourMeters F X := by
  obtain ⟨C,penalty,makes,orders⟩ := analytic_existence.{u,v} g.core (GaugeGroup.coreSimple hg) b hb
  refine ⟨C,penalty,makes,regular C hg makes,fun p => ?_⟩
  obtain ⟨q,S,F,L,Q,M,X,ordered,uv,cal,core,recon,ope,nested,trace,same,contacts,basis,thresholds,first,four⟩ := orders p
  exact ⟨q,S,F,L,Q,M,X,
    ⟨wilsonLimit F Q ordered, publicReconstruction F Q L core.reconstruction,
      publicOPE F Q ope, publicTrace F Q hg trace⟩,
    contactDistribution F M contacts, ordered,uv,cal,core,recon,
    fun i => view_axioms _ (core.reconstruction.isTheory i),
    ope,nested,trace,same,contacts,basis,thresholds,first,four⟩

end OctoberRecovery

#print axioms OctoberRecovery.analytic_at_order
#print axioms OctoberRecovery.analytic_existence
#print axioms OctoberRecovery.detailed_construction
