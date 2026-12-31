import TargetProductReadings.Patches

/-! A finite collection of ordered product patches covers each compact set of ordered configurations. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {k : ℕ}

theorem patches {K : Set (Sites k)} (hK : IsCompact K) (ho : K ⊆ ordered k) :
    ∃ s : Finset (Factors k), (∀ u ∈ s, Cuts u) ∧
      ∀ y ∈ K, ∃ u ∈ s, Boundary.tensor u y = 1 := by
  classical
  let U (u : {u : Factors k // Cuts u}) := interior {y | Boundary.tensor u.val y = 1}
  have h : K ⊆ ⋃ u, U u := by
    intro y hy
    obtain ⟨u,hu,he⟩ := patch_at (ho hy)
    exact mem_iUnion.mpr ⟨⟨u,hu⟩,mem_interior_iff_mem_nhds.mpr he⟩
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover U (fun _ => isOpen_interior) h
  refine ⟨t.image Subtype.val,?_,?_⟩
  · intro u hu
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hu
    exact v.property
  · intro y hy
    obtain ⟨u,hu,huy⟩ := mem_iUnion₂.mp (ht hy)
    exact ⟨u.val,Finset.mem_image_of_mem _ hu,(show y ∈ {z | Boundary.tensor u.val z = 1} from interior_subset huy)⟩

def pairFactors (u v : Factors k) : Factors k :=
  fun i => SchwartzMap.smulLeftCLM ℂ (u i) (v i)

theorem pair_apply (u v : Factors k) (i : Fin k) (x : Space) :
    pairFactors u v i x = u i x * v i x :=
  SchwartzMap.smulLeftCLM_apply_apply (u i).hasTemperateGrowth _ _

theorem Cuts.multiply {u : Factors k} (hu : Cuts u) (v : Factors k) : Cuts (pairFactors u v) := by
  obtain ⟨D,h,b⟩ := hu
  refine ⟨D,h,fun i => (outside (h.compact i).isClosed _).mpr fun x hx => ?_⟩
  rw [pair_apply,(outside (h.compact i).isClosed _).mp (b i) x hx,zero_mul]

theorem tensor_mul (u v : Factors k) (y : Sites k) :
    Boundary.tensor (pairFactors u v) y = Boundary.tensor u y * Boundary.tensor v y := by
  simp only [Boundary.tensor_apply,pair_apply,Finset.prod_mul_distrib]

end
end TargetReconstruction.UniformOrder
