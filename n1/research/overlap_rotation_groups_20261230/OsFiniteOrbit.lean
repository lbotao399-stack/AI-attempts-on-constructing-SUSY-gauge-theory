import OsFiniteIntegral
import OsFiniteSpace

/-!
# A finite family of kernels spans the orbit of its Haar integral
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


theorem finite_average : OrbitClaim := by
  intro _ _ μ _ H _ _ _ W c f q v
  obtain ⟨I,i,F,a,e⟩ := q
  let b := fun j => spinAverage μ W (F j) v
  let M := Submodule.span ℂ (Set.range b)
  letI : FiniteDimensional ℂ M := FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
  apply finite_of_span M
  intro x
  rw [average_move μ c]
  have p (k : rotations) :
      f (x⁻¹ * k) • W k v = ∑ j, a x⁻¹ j • (F j k • W k v) := by
    rw [e,Finset.sum_smul]
    simp only [smul_smul]
  simp only [p]
  rw [integral_finset_sum _ (fun j _ =>
    rotation_integrable μ (continuous_const.smul ((F j).continuous.smul (c v))))]
  apply M.sum_mem
  intro j _
  rw [integral_smul]
  exact M.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)

#print axioms OsReflection.finite_average
end OsReflection
