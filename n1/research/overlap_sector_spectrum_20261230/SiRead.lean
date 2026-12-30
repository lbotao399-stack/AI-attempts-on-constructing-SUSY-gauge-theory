import SiMoment

/-!
# Norm bounds, adjoints and positive support in one representation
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

theorem read_values : ReadClaim := by
  intro T X t c y S g μ _ i r s a E p z q ρ l V
  have k := corner_value s a p q V
  let B := g.symm (ρ V)
  obtain ⟨D,⟨u,v⟩,_⟩ := (SectorValue.algebra s a E p z q V).2.2.2
  have n : ‖ρ V‖ = ‖z V‖ := calc
    _ = ‖g B‖ := by rw [show g B = ρ V from g.apply_symm_apply _]
    _ = ‖B.val‖ := i.norm_map_of_map_zero (map_zero g) B
    _ = ‖D‖ := congrArg norm (lift_unique s (l V) u)
    _ = _ := v
  refine ⟨n,fun x => (ContinuousMap.norm_coe_le_norm _ x).trans_eq n,?_,
    moments s r l V k,square s r l V,positive s r l V k,?_⟩
  · have e : ρ (T.star V) = star (ρ V) := by
      apply g.symm.injective
      change g.symm (ρ (T.star V)) = g.symm (star (ρ V))
      rw [map_star]
      apply Subtype.ext
      apply lift_unique s (l _)
      rw [adjoint_value s p q V]
      exact star_lift s k (l V)
    intro x
    rw [e]
    rfl
  · intro h e
    have j : ρ V = 0 := norm_eq_zero.mp (n.trans (e ▸ norm_zero))
    have b : {x | ρ V x ≠ 0} = ∅ := by ext; simp [j]
    rw [b,measure_empty] at h
    exact lt_irrefl _ h

#print axioms SectorSign.read_values
end SectorSign
