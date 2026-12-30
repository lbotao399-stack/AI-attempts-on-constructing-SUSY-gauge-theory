import CptwRow

/-!
# Equivalent scalar detection using a fixed hierarchy of finite partitions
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
open ReconstructedSectors MeasurableSpace ProbabilityTheory
namespace SourcedLimits
variable {T : Theory}

variable {C : Central T} {A : Set (Sample T)} {r : A → C.Λ → (T.L × ℂ) →ₗ[ℂ] ℂ}

theorem grid_equiv (l : LabelSpaces T) (i : A.Countable) (a : EventTable C r) :
    (∀ᵐ x ∂C.μ, ∀ n, ∃ S : Finset A, ∀ V ∈ T.dim n, ∀ c : ℂ,
      (∀ j ∈ S, Tendsto (cellRow C x j.val (V,c)) atTop (𝓝 0)) → V = 0) ↔
    ∀ᵐ x ∂C.μ, Separates T (fun j => r j x) := by
  letI := i.to_subtype
  have q := ae_all_iff.mpr fun j => cell_row l a j
  constructor
  · intro h
    filter_upwards [q,h] with x u e
    intro n
    obtain ⟨S,p⟩ := e n
    refine ⟨S,fun V v c hc => p V v c fun j hj => ?_⟩
    rw [← hc j hj]
    exact u j (V,c)
  intro h
  filter_upwards [q,h] with x u e
  intro n
  obtain ⟨S,p⟩ := e n
  exact ⟨S,fun V v c hc => p V v c fun j hj => tendsto_nhds_unique (u j (V,c)) (hc j hj)⟩

theorem grids : GridClaim := by
  intro T l f C a
  have e : GridTests C ↔ FiniteTests C := by
    constructor
    · obtain ⟨F,h⟩ := a
      rintro ⟨A,i,p,q⟩
      have t := samples_table f h p
      exact ⟨A,i,p,_,t,(grid_equiv l i t).mp q⟩
    rintro ⟨A,i,p,r,t,q⟩
    exact ⟨A,i,p,(grid_equiv l i t).mpr q⟩
  exact ⟨e,e.trans (observable l f C a).symm⟩

#print axioms SourcedLimits.grid_equiv
#print axioms SourcedLimits.grids
end SourcedLimits
