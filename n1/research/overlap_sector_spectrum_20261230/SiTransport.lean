import SiAuto

/-!
# The homeomorphism has fourth power one and transports every old field
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSymmetry SectorSpectrum SectorValue
namespace SectorSign
variable {T : Theory}

open WeakDual

theorem transport : TransportClaim := by
  intro T X t c y ms S g μ b q M γ s a u h d G m
  obtain ⟨α,k⟩ := restrict_action b s a u h d m
  obtain ⟨σ,⟨p,e⟩,unique⟩ := q α (fun B => by rw [k,state m])
  have i : Induces T g G σ := by
    intro B C v x
    rw [show C = α B from Subtype.ext (v.trans (k B).symm),e]
  refine ⟨σ,⟨p,i,?_,?_⟩,?_⟩
  · intro x
    apply (CharacterSpace.homeoEval X ℂ).injective
    apply CharacterSpace.ext
    intro f
    obtain ⟨B,rfl⟩ := g.surjective f
    change g B (σ (σ (σ (σ x)))) = g B x
    have r : α (α (α (α B))) = B := by
      apply Subtype.ext
      rw [k,k,k,k,act_four h d m]
    rw [← e,← e,← e,← e,r]
  · intro E r z l ρ f V v x
    have o := conjugate_lift s a u h d m (f V)
    rw [covariance s h G m E r z l _ v] at o
    have w := i _ _ (lift_unique s (f (γ V)) o) x
    rwa [g.apply_symm_apply,g.apply_symm_apply] at w
  · intro τ j
    exact unique τ ⟨j.1,fun B x => (j.2.1 B _ (k B) x).symm⟩

#print axioms SectorSign.transport
end SectorSign
