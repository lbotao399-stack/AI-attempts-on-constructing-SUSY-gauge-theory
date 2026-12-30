import OsFiniteClaim

/-!
# Finite orbits form a linear subspace of the representation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {W : rotations →* (H ≃ₗᵢ[ℂ] H)}

theorem finite_of_span {v : H} (M : Submodule ℂ H) [FiniteDimensional ℂ M]
    (h : ∀ k, W k v ∈ M) : FiniteOrbit W v := by
  apply Submodule.finiteDimensional_of_le (S₂ := M)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact h k

theorem orbit_zero (W : rotations →* (H ≃ₗᵢ[ℂ] H)) : FiniteOrbit W 0 :=
  finite_of_span ⊥ (fun _ => by simp)

theorem orbit_add {u v : H} (a : FiniteOrbit W u) (b : FiniteOrbit W v) :
    FiniteOrbit W (u+v) := by
  let M x := Submodule.span ℂ (Set.range (fun k => W k x))
  letI : FiniteDimensional ℂ (M u) := a
  letI : FiniteDimensional ℂ (M v) := b
  apply finite_of_span (M u ⊔ M v)
  intro k
  rw [map_add]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨k,rfl⟩) (Submodule.subset_span ⟨k,rfl⟩)

theorem orbit_smul {v : H} (a : FiniteOrbit W v) (z : ℂ) : FiniteOrbit W (z • v) := by
  let M := Submodule.span ℂ (Set.range (fun k => W k v))
  letI : FiniteDimensional ℂ M := a
  apply finite_of_span M
  intro k
  rw [map_smul]
  exact M.smul_mem _ (Submodule.subset_span ⟨k,rfl⟩)

def finiteSpace (W : rotations →* (H ≃ₗᵢ[ℂ] H)) : Submodule ℂ H where
  carrier := {v | FiniteOrbit W v}
  add_mem' := orbit_add
  zero_mem' := orbit_zero W
  smul_mem' := fun z _ h => orbit_smul h z

#print axioms OsReflection.finite_of_span
#print axioms OsReflection.orbit_zero
#print axioms OsReflection.orbit_add
#print axioms OsReflection.orbit_smul
#print axioms OsReflection.finiteSpace
end OsReflection
