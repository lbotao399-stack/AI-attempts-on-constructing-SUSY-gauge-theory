import OrderedIndex.Family

/-! Splittings of the label filtration which respect all four reflections and the order-four action simultaneously. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate
open LatticeGap LatticeDag.Symmetry LatticeCharacter
open LatticeDag.OneMap
namespace OrderedIndex

def averageProjection (p : Label →ₗ[ℂ] Label) : Label →ₗ[ℂ] Label :=
  (2 : ℂ)⁻¹ • (p + lQuarter.comp (p.comp (lQuarter.comp (lQuarter.comp lQuarter))))

theorem averageProjection_eq (p : Label →ₗ[ℂ] Label) (V : Label) :
    averageProjection p V =
      (2 : ℂ)⁻¹ • (p V + lQuarter (p (lQuarter (lQuarter (lQuarter V))))) := rfl

theorem averaged_quarter {p : Label →ₗ[ℂ] Label} (h : ∀ V, p (lpar V) = lpar (p V))
    (V : Label) : averageProjection p (lQuarter V) = lQuarter (averageProjection p V) := by
  rw [averageProjection_eq, averageProjection_eq, lQuarter_four, map_smul,
      map_add, LatticeCharacter.square (p _), ← h, ← LatticeCharacter.square,
      lQuarter_four (lQuarter V), add_comm]

theorem split_filtration (n : ℕ) :
    ∃ p : Label →ₗ[ℂ] Label, ((∀ V, p V ∈ Label.dim n) ∧ ∀ V ∈ Label.dim n, p V = V) ∧
      (∀ μ V, p (lrefl μ V) = lrefl μ (p V)) ∧ ∀ V, p (lQuarter V) = lQuarter (p V) := by
  obtain ⟨p,⟨range,fix⟩,refl,parity⟩ := exists_proj n
  refine ⟨averageProjection p,⟨?_,?_⟩,?_,averaged_quarter parity⟩
  · intro V
    rw [averageProjection_eq]
    exact Submodule.smul_mem _ _ (add_mem (range V) (lQuarter_dim _ _ (range _)))
  · intro V h
    rw [averageProjection_eq,fix V h,
        fix _ (lQuarter_dim n _ (lQuarter_dim n _ (lQuarter_dim n _ h))), lQuarter_four,
        ← two_smul ℂ V, inv_smul_smul₀ (two_ne_zero (α := ℂ))]
  · intro μ V
    simp only [averageProjection_eq,reflection,refl,map_smulₛₗ,map_inv₀,map_ofNat,map_add]

end OrderedIndex

#print axioms OrderedIndex.averageProjection_eq
#print axioms OrderedIndex.averaged_quarter
#print axioms OrderedIndex.split_filtration
