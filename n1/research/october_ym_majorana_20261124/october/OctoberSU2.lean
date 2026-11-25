-- SPDX-License-Identifier: Apache-2.0
import OctoberEndpoints
import SU2Dimension
import ConcreteSU2

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace OctoberRecovery
open YangMills YM YM.Spec YM.OPE.Orbits YMReview.Acceptance Filter MeasureTheory
open scoped Topology

/-- The normalized Wilson law on this exact family uses half the source
inverse coupling in the external unnormalized-trace action. The trace,
running limits, hierarchy and contacts all use the displayed final table. -/
theorem su2_funded_observables (b : ℝ) (hb : 0 < b) :
    let C := (Independent.fundedRun (GaugeGroup.coreSimple su2Simple) hb).family
    C.path.levels.clock.kernel.penalty = b ∧ WilsonRegularity (wilsonFamily C) ∧
      ∀ p : Extraction.Order,
      ∃ (q : Extraction.Order) (B : ℕ → ℝ) (S : Table C.book) (F : Final C (p.refine q) S)
        (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)
        (M : Contacts.Devices F.sector.derivatives),
        Accepted su2Simple F ∧ M.basis = Q.port ∧
        (hierarchy F Q).Properties (p.refine q).per ∧ (hierarchy F Q).Contacts ∧
        YMReview.OPE.CommonOPE (hierarchy F Q) ∧ su2.n + 1 = 2 ∧
        (∀ N k, MeasurePreserving (YMLGTBridge.configEquiv su2 (C.side N k))
          (ymMeasure su2.image (su2.n + 1) 4 (C.side N k).val (C.beta N k / 2) Finset.univ)
          (wilsonLaw su2 (C.side N k) (C.beta N k) su2.core.probHaar) ∧
          ymMeasure su2.image (su2.n + 1) 4 (C.side N k).val (C.beta N k / 2) Finset.univ Set.univ = 1) ∧
        (wilsonFamily C).Converges (p.refine q).per (fun v x => S.read x v) ∧
        Tendsto (fun x : SpaceTime => YMAFBridge.K₂ F x * ‖x‖ ^ 8 * uvLog 1 x ^ 2)
          (𝓝[≠] 0) (𝓝 (9 / Real.pi ^ 4)) ∧
        (∀ m, (p.refine q).limits (fun _ => True) (fun N k => C.path.β N k m) (B m)) ∧
        Tendsto (fun m => B m / C.S.scale m) atTop (𝓝 (11 / (3 * Real.pi ^ 2))) ∧
        B 0 = C.path.levels.clock.bar ∧ StrictMono B ∧
        ∀ m n, m < n →
          0 < (B n - B m) / (C.S.scale n - C.S.scale m) ∧
          |(B n - B m) / (C.S.scale n - C.S.scale m) - 11 / (3 * Real.pi ^ 2)| ≤
            min ((11 / (3 * Real.pi ^ 2)) / 4) (((C.path.levels.clock.J (m+1) : ℝ)^2)⁻¹) := by
  let C := (Independent.fundedRun (GaugeGroup.coreSimple su2Simple) hb).family
  obtain ⟨penalty, reg, orders⟩ := from_construction_run su2 su2Simple b hb
  refine ⟨penalty, reg, fun p => ?_⟩
  obtain ⟨q, B, S, F, Q, M, limits, running, accepted, basis, properties, contacts,
    common, bottom, increasing, secants⟩ := orders p
  have slope : su2.core.slopeConstant = 11 / (3 * Real.pi ^ 2) :=
    YM.OctoberReview.su2_slope_constant
  rw [slope] at running secants
  refine ⟨q, B, S, F, Q, M, accepted, basis, properties, contacts, common, rfl, ?_,
    accepted.lattice.public_limit, YM.OctoberReview.su2_trace_limit_of_color accepted.trace_uv.leading,
    limits, running, bottom, increasing, ?_⟩
  · intro N k
    have law := accepted.lattice.finite_law N k
    have mass := law.measure_preimage_equiv Set.univ
    rw [Set.preimage_univ, YangMills.law_eq] at mass
    have normalized := mass.trans (measure_univ (μ := YM.Wilson.law su2.core (C.side N k) (C.beta N k)))
    simpa only [show su2.n + 1 = 2 from rfl, Nat.cast_ofNat] using And.intro law normalized
  · intro m n hmn
    have estimate := secants m n hmn
    refine ⟨?_, estimate⟩
    change 0 < (B n - B m) / (C.S.scale n - C.S.scale m)
    have lower : -((11 / (3 * Real.pi ^ 2)) / 4) ≤
        (B n - B m) / (C.S.scale n - C.S.scale m) - 11 / (3 * Real.pi ^ 2) :=
      (abs_le.mp (estimate.trans (min_le_left _ _))).1
    have pos : (0 : ℝ) < 11 / (3 * Real.pi ^ 2) := by positivity
    linarith only [lower, pos]

/-- The exact public concrete SU(2) theorem, projected from the numeric result. -/
theorem su2_theory : ∃ C : WilsonFamily su2, WilsonRegularity C ∧
    ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
      ∃ T : Hierarchy C, T.Properties (p ∘ q) := by
  let C := (Independent.fundedRun (GaugeGroup.coreSimple su2Simple) (b := 1) zero_lt_one).family
  obtain ⟨_, reg, orders⟩ := su2_funded_observables 1 zero_lt_one
  refine ⟨wilsonFamily C, reg, fun p hp => ?_⟩
  let requested : Extraction.Order := ⟨.full, ⟨p, hp⟩⟩
  obtain ⟨q, _, S, F, Q, _, _, _, properties, _⟩ := orders requested
  exact ⟨q.per, q.per.monotone, hierarchy F Q, properties⟩

end OctoberRecovery

#print axioms OctoberRecovery.su2_funded_observables
#print axioms OctoberRecovery.su2_theory
