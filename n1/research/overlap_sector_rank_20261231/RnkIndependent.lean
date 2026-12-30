import RnkSize

/-!
# Lifting a free basis modulo the free null space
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
open LatticeDag.Split LatticeDag.Construct LatticeDag.BoundsSplit ReconstructedSectors
namespace SourcedLimits
variable {T : Theory}

open LatticeGap.Xi LatticeDag.NameList LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)

variable {P : Programme} {op : Selection P.R → LatticeDag.Construct.Moves}
    {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

open Module LatticeDag.RingSplit

theorem free_lift {H V : Type} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (N : Submodule ℂ V)
    (h : finrank ℂ H + finrank ℂ N = finrank ℂ V) :
    ∃ F : H →ₗ[ℂ] V, ∀ u, F u ∈ N → u = 0 := by
  have e : finrank ℂ H = finrank ℂ (V ⧸ N) := by
    exact Nat.add_right_cancel (h.trans N.finrank_quotient_add_finrank.symm)
  obtain ⟨F⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq e
  obtain ⟨G,r⟩ := N.mkQ.exists_rightInverse_of_surjective N.range_mkQ
  refine ⟨G.comp F.toLinearMap,fun u hu => ?_⟩
  have a : G (F u) ∈ LinearMap.ker N.mkQ := by
    rw [Submodule.ker_mkQ]
    exact hu
  rw [LinearMap.mem_ker,← LinearMap.comp_apply,r,LinearMap.id_apply] at a
  exact F.map_eq_zero_iff.mp a

theorem independent_of_ranks (h : FreeRanks) : FreeIndependent := by
  intro n
  apply free_lift (freeNull.comap (Label.dim n).subtype)
  simpa only [Free.X,finrank_euclideanSpace_fin,finrank_comap_subtype] using h n

theorem independent_bound (h : FreeIndependent) (n : ℕ) :
    freeM.d n + finrank ℂ ↥(freeNull ⊓ Label.dim n) ≤ finrank ℂ (Label.dim n) := by
  let N := freeNull.comap (Label.dim n).subtype
  obtain ⟨F,i⟩ := h n
  have hi : Function.Injective (N.mkQ.comp F) := by
    refine (injective_iff_map_eq_zero _).mpr fun u hu => i u ?_
    have a : F u ∈ LinearMap.ker N.mkQ := hu
    rw [Submodule.ker_mkQ] at a
    exact a
  have z := Nat.add_le_add_right (LinearMap.finrank_le_finrank_of_injective hi) (finrank ℂ N)
  rw [Submodule.finrank_quotient_add_finrank] at z
  simpa only [Free.X,finrank_euclideanSpace_fin,N,finrank_comap_subtype] using z

#print axioms SourcedLimits.free_lift
#print axioms SourcedLimits.independent_of_ranks
#print axioms SourcedLimits.independent_bound
end SourcedLimits
