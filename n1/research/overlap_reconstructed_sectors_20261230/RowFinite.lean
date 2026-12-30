import RowClaim

/-!
# Reducing arbitrary scalar equations to a finite set at each label dimension
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
namespace ReconstructedSectors
variable {T : Theory}

theorem select_kernels {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (p : ι → V →ₗ[ℂ] ℂ) :
    ∃ s : Finset ι, ∀ x, (∀ i ∈ s, p i x = 0) → ∀ i, p i x = 0 := by
  obtain ⟨s,hs⟩ := Finset.exists_inf_le (fun i => LinearMap.ker (p i))
  refine ⟨s,fun x hx i => ?_⟩
  exact hs i (Submodule.mem_finset_inf.mpr fun j hj => LinearMap.mem_ker.mpr (hx j hj))

theorem finite_iff {ι : Type} (h : LabelSpaces T) (r : ι → (T.L × ℂ) →ₗ[ℂ] ℂ) :
    Separates T r ↔ ∀ V c, (∀ j, r j (V,c) = 0) → V = 0 := by
  constructor
  · intro a V c e
    obtain ⟨n,hn⟩ := h.dim_top V
    obtain ⟨s,k⟩ := a n
    exact k V hn c fun j _ => e j
  intro b n
  letI := h.dim_finite n
  let d : (T.dim n × ℂ) →ₗ[ℂ] T.L × ℂ := (T.dim n).subtype.prodMap LinearMap.id
  obtain ⟨s,k⟩ := select_kernels fun j => (r j).comp d
  exact ⟨s,fun V hV c e => b V c (k (⟨V,hV⟩,c) e)⟩

#print axioms ReconstructedSectors.select_kernels
#print axioms ReconstructedSectors.finite_iff
end ReconstructedSectors
