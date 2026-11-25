-- SPDX-License-Identifier: Apache-2.0
import YM.R2I.Campaign.Accepted

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace OctoberRecovery
open YM YM.PhysicalNext YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Legato
open YM.PhysicalNext.Repeat.Daisy.Charity.RG12 YM.PhysicalNext.Repeat.Legato.R2I
open YM.FullVolume YM.FullVolume.Final YM.Extraction Campaign

universe u

/-- First keep the inverse couplings of the given run on a common mesh and
period refinement. Extract the fields from that order and retain both limits. -/
theorem funded_refinements {G : Gauge} {R : Run G} {T : Campaign R} {Δ : Decal G}
    (W : Pillars R T) (hG : G.Simple) (funded : Funded Δ R T) (f : Order) :
    ∃ (g : Order) (B : ℕ → ℝ),
      (∀ m, (f.refine g).limits (fun _ => True) (fun N p => R.family.path.β N p m) (B m)) ∧
      ∃ (w : Order) (S : Table R.family.book) (F : Spec.Final R.family (f.refine (g.refine w)) S)
        (X : Climb.Scaling S) (L : EveryPhase.Almanac F)
        (P : OPE.Orbits.Reader F.sector.derivatives F.sector.turns F.room.kernel.spin),
        (∀ m, (f.refine (g.refine w)).limits (fun _ => True) (fun N p => R.family.path.β N p m) (B m)) ∧
        (Order.mk Sequence.full (f.refine (g.refine w)).per).Ordered R.family S ∧
        PositionsUV R.family Sequence.full ∧ Pert.FirstExtension F X ∧
        EveryPhase.Completed F L ∧ Trace.Target.Result.{u} F hG ∧
        OPE.Facilities R.family (f.refine (g.refine w)) S ∧
        OPE.Orbits.Foundation F P ∧ OPE.Nesting.Uniform F P := by
  obtain ⟨g, B, initial⟩ := PertExtension.Running.extraction R.family R.makes f
  refine ⟨g, B, initial, ?_⟩
  have logPackage := funded.logPackage W hG
  obtain ⟨w, S, F, X, services, first⟩ := R.extractible17 hG logPackage.toPackage (f.refine g)
  obtain ⟨L, phases⟩ := EveryPhase.all_characters F
  let t := F.phase.transport
  obtain ⟨p, coherent⟩ := OPE.Prescription.chosen F.room.kernel.laws.toSymmetric t.injection
  let P : OPE.Orbits.Reader F.sector.derivatives F.sector.turns F.room.kernel.spin :=
    ⟨p, coherent, F.room.kernel, t.injection, t.rights, t.spots⟩
  have eqOrder : f.refine (g.refine w) = (f.refine g).refine w := rfl
  refine ⟨w, ?_⟩
  rw [eqOrder]
  exact ⟨S, F, X, L, P, fun m => Order.retained (g := w) (initial m),
    from_spec ((f.refine g).refine w) ⟨F⟩ (funded.jewel W hG).fullMesh,
    (funded.jewel W hG).fullMesh, first, phases,
    Trace.Target.assembled F hG (Trace.arenaT F hG (Trace.crest_ready F hG (funded.gallery _))),
    ⟨services, _, _, _, logPackage⟩, OPE.Orbits.produce F P services, OPE.Nesting.uniform F P services⟩

end OctoberRecovery

#print axioms OctoberRecovery.funded_refinements
