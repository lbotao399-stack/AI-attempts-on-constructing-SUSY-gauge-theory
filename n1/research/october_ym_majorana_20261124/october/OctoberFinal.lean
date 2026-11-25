-- SPDX-License-Identifier: Apache-2.0
import TraceBridge
import ContactBridge
import ContactSpec
import OPESpec

/- The three public conclusions below are derived for the very same hierarchy.
   This file needs the specification of the analytic endpoint, and does not
   import its proof or either of the review endpoint proofs. -/
set_option autoImplicit false
noncomputable section

namespace OctoberRecovery
open YangMills YM YM.Spec YM.Nonperturbative YM.OPE.Orbits
open Filter
open scoped Topology

private theorem common_radius {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    (h : T.OperatorProductExpansion) : YMReview.OPE.CommonOPE T := by
  constructor
  · intro n a j i M η ε hM hη hε
    obtain ⟨ρ, hρ, bound⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp
      (h.coefficients a M η ε hM hη hε j i)
    exact ⟨ρ, hρ, fun _ hr hrρ => bound ⟨hr, hrρ⟩⟩
  · intro n m a b D M η c ε hM hη hc hε
    obtain ⟨ρ, hρ, bound⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp
      (h.remainder a b M η c ε hM hη hc hε D)
    exact ⟨ρ, hρ, fun _ hr hrρ s x o y hx hy => bound ⟨hr, hrρ⟩ x o y hx hy s⟩

/-- Keep the full UV sequence and the given volume sequence. The contact
    distribution, coefficients, and phase-independent radius are on F and Q. -/
theorem public_of_final {g : GaugeGroup} (hg : g.IsSimple) {C : Family g.core}
    {p : Extraction.Order} {S : Table C.book} (F : Final C p S)
    (L : EveryPhase.Almanac F)
    (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)
    (M : Contacts.Devices F.sector.derivatives)
    (ordered : (Extraction.Order.mk .full p.per).Ordered C S)
    (reconstruction : EveryPhase.Completed F L)
    (ope : Headline.SeparatedOPE F Q) (trace : Headline.TraceExclusions.{0,0} F)
    (contacts : Contacts.Solstice.MultipleLight F M) :
    (hierarchy F Q).Properties p.per ∧ (hierarchy F Q).Contacts ∧
      YMReview.OPE.CommonOPE (hierarchy F Q) := by
  have expansion := publicOPE F Q ope
  exact ⟨⟨wilsonLimit F Q ordered, publicReconstruction F Q L reconstruction,
          expansion, publicTrace F Q hg trace⟩,
    contactDistribution F M contacts, common_radius expansion⟩

/-- The prescribed penalty precedes C. C precedes every requested extraction.
    The equality of contact and OPE bases is carried through the construction. -/
theorem public_of_analytic_existence (g : GaugeGroup) (hg : g.IsSimple) (b : ℝ)
    (h : Headline.WilsonExistence.{0,0} g.core (GaugeGroup.coreSimple hg) b) :
    ∃ C : Family g.core, C.path.levels.clock.kernel.penalty = b ∧
      WilsonRegularity (wilsonFamily C) ∧
      ∀ p : Extraction.Order, ∃ (q : Extraction.Order) (S : Table C.book)
        (F : Final C (p.refine q) S)
        (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)
        (M : Contacts.Devices F.sector.derivatives),
        M.basis = Q.port ∧ (hierarchy F Q).Properties (p.refine q).per ∧
          (hierarchy F Q).Contacts ∧ YMReview.OPE.CommonOPE (hierarchy F Q) := by
  obtain ⟨C, penalty, makes, orders⟩ := h
  refine ⟨C, penalty, regular C hg makes, fun p => ?_⟩
  obtain ⟨q, S, F, L, Q, M, _, ordered, _, _, core, _, ope, _, trace, same,
    contacts, _⟩ := orders p
  exact ⟨q, S, F, Q, M, same,
    public_of_final hg F L Q M ordered core.reconstruction ope trace contacts⟩

end OctoberRecovery

#print axioms OctoberRecovery.public_of_final
#print axioms OctoberRecovery.public_of_analytic_existence
