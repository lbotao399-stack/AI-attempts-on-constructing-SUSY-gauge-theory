import FdGramClaim
import GoT.Compat

/-!
# Solvability of the finite normal equations, including singular Gram matrices
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {I : Type} (E : I → H)

def finiteWords (s : Finset I) : Submodule ℂ H :=
  Submodule.span ℂ (Set.range fun i : s => E i)

def combination (s : Finset I) (c : s → ℂ) : H := ∑ i : s, c i • E i

theorem finite_mem {s : Finset I} {i : I} (h : i ∈ s) : E i ∈ finiteWords E s :=
  Submodule.subset_span (Set.mem_range.mpr ⟨⟨i,h⟩,rfl⟩)

theorem finite_mono {s t : Finset I} (h : s ⊆ t) : finiteWords E s ≤ finiteWords E t := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  exact finite_mem E (h i.property)

theorem combination_mem (s : Finset I) (c : s → ℂ) : combination E s c ∈ finiteWords E s :=
  (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨c,rfl⟩

theorem combination_read (w : H) (s : Finset I) (c : s → ℂ) :
    ⟪w,combination E s c⟫_ℂ = ∑ i : s, c i * ⟪w,E i⟫_ℂ := by
  simp only [combination,inner_sum,inner_smul_right]

theorem normal_exists (v : H) (s : Finset I) :
    ∃ c, Normal (fun i j => ⟪E i,E j⟫_ℂ) (fun i => ⟪E i,v⟫_ℂ) s c := by
  let W := finiteWords E s
  letI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have k : W.starProjection v ∈ W := Submodule.starProjection_apply_mem _ _
  obtain ⟨c,e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp k
  refine ⟨c,fun i => ?_⟩
  have q := Submodule.starProjection_inner_eq_zero (K := W) v (E i) (finite_mem E i.property)
  have j : ⟪E i,v - W.starProjection v⟫_ℂ = 0 := by rw [← inner_conj_symm,q,map_zero]
  rw [inner_sub_right] at j
  change combination E s c = W.starProjection v at e
  rw [← combination_read,e]
  exact (sub_eq_zero.mp j).symm

#print axioms FieldReconstruction.finiteWords
#print axioms FieldReconstruction.combination
#print axioms FieldReconstruction.finite_mem
#print axioms FieldReconstruction.finite_mono
#print axioms FieldReconstruction.combination_mem
#print axioms FieldReconstruction.combination_read
#print axioms FieldReconstruction.normal_exists
end FieldReconstruction
