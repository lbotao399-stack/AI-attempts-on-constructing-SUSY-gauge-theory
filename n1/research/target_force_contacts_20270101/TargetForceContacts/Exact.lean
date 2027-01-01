import TargetForceContacts.Finite

/-! The integrated centered observable equals the signed deletion, including both orientations of the force. -/

namespace TargetForceContacts
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open TargetOverlapRow
variable (x : Paper.Lattice N) (μ : Fin 4) (a : Fin 3) (r : Fin 4)
variable (y : Paper.Lattice N) (ρ σ t : Fin 4)

theorem force_identity (β : ℝ) (hc : IsCutoff c)
    (hx : x ≠ y) (hp : x - unitStep μ ≠ y) :
    Integrable (law β c (forceSite x μ a r y ρ σ t (wilsonFamily N β hc))) (gaugeMeasure (N*2)) ∧
    expectation β c (forceSite x μ a r y ρ σ t (wilsonFamily N β hc)) =
      expectation β c (both x μ a r y ρ σ t) := by
  have h := difference_zero x μ a r y ρ σ t β hc hx hp
  have k := both_integrable x μ a r y ρ σ t β hc
  let w := wilsonFamily N β hc
  have e : law β c (forceSite x μ a r y ρ σ t w) =
      fun U => law β c (diffSite x μ a r y ρ σ t w) U + law β c (both x μ a r y ρ σ t) U := by
    funext U
    rw [diffSite_eq, law_sub, sub_add_cancel]
  rw [← reading_law, ← reading_law β c (both x μ a r y ρ σ t), e, integral_add h.1 k, h.2, zero_add]
  exact ⟨h.1.add k, rfl⟩

def physicalForce (β : ℝ) (hc : IsCutoff c) : ℂ :=
  (4/(β : ℂ))/2 * ((-1/2 : ℂ) *
    expectation β c (forceSite x μ a r y ρ σ t (wilsonFamily N β hc)))

theorem physical_eq (β : ℝ) (hc : IsCutoff c)
    (hx : x ≠ y) (hp : x - unitStep μ ≠ y) :
    physicalForce x μ a r y ρ σ t β hc = normalized x μ a r y ρ σ t β c := by
  rw [physicalForce, (force_identity x μ a r y ρ σ t β hc hx hp).2, normalized, neg_mul_neg]

theorem force_bound {β : ℝ} (hb : 0 < β) (hc : IsCutoff c) (s : OnSupport N c)
    (m : ℕ) (d : 1 + m * 2 < separation y x) :
    ‖physicalForce x μ a r y ρ σ t β hc‖ ≤
      siteCost m * √(1 + 2 * ‖actualCenterSecond N β c‖) / β := by
  obtain ⟨hx,hp⟩ := sites x μ y m d
  rw [physical_eq x μ a r y ρ σ t β hc hx hp]
  exact physical_pair x μ a r y ρ σ t hb hc s m d

end
end TargetForceContacts

#print axioms TargetForceContacts.force_identity
#print axioms TargetForceContacts.physicalForce
#print axioms TargetForceContacts.physical_eq
#print axioms TargetForceContacts.force_bound
