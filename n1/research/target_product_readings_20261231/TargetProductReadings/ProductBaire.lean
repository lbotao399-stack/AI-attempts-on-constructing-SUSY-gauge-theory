import TargetProductReadings.Boxes
import TargetUniformOrder.Baire

/-! Pointwise bounded readings give an open rectangle on which all readings are bounded. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {k : ℕ} {D : Box k} {A : ℕ → TestSpace (Sites k) →ₗ[ℂ] ℂ}

abbrev Inputs (D : Box k) := ∀ i, testsOn (D i)

def vals (u : Inputs D) : Factors k := fun i => (u i).val

def levelSet (A : ℕ → TestSpace (Sites k) →ₗ[ℂ] ℂ) (D : Box k) (N : ℕ) : Set (Inputs D) :=
  {u | ∀ n, ‖A n (Boundary.tensor (vals u))‖ ≤ N}

theorem levels (h : Separated D)
    (hc : ∀ n, Continuous (fun u : Inputs D => A n (Boundary.tensor (vals u))))
    (hb : ∀ u, InBox u D → ∃ C : ℝ, ∀ n, ‖A n (Boundary.tensor u)‖ ≤ C) :
    ∃ N : ℕ, (interior (levelSet A D N)).Nonempty := by
  letI : (𝓤 (TestSpace Space)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  letI := test_complete Space
  letI : ∀ i, CompleteSpace (testsOn (D i)) :=
    fun i => (closed_tests (h.compact i).isClosed).isComplete.completeSpace_coe
  letI : Nonempty (Inputs D) := ⟨fun i => ⟨0,support_zero _⟩⟩
  have hcl (N : ℕ) : IsClosed (levelSet A D N) := by
    unfold levelSet
    rw [setOf_forall]
    exact isClosed_iInter fun n => isClosed_le (hc n).norm continuous_const
  apply nonempty_interior_of_iUnion_of_closed hcl
  refine eq_univ_of_forall fun u => ?_
  obtain ⟨C,hC⟩ := hb (vals u) (fun i => (u i).property)
  exact mem_iUnion.mpr ⟨⌈C⌉₊,fun n => (hC n).trans (Nat.le_ceil _)⟩

theorem open_rectangle (h : Separated D)
    (hc : ∀ n, Continuous (fun u : Inputs D => A n (Boundary.tensor (vals u))))
    (hb : ∀ u, InBox u D → ∃ C : ℝ, ∀ n, ‖A n (Boundary.tensor u)‖ ≤ C) :
    ∃ (N : ℕ) (g : Inputs D) (U : ∀ i, Set (testsOn (D i))),
      (∀ i, U i ∈ 𝓝 (g i)) ∧
      ∀ v : Inputs D, (∀ i, v i ∈ U i) → ∀ n, ‖A n (Boundary.tensor (vals v))‖ ≤ N := by
  obtain ⟨N,g,hg⟩ := levels h hc hb
  replace hg := mem_interior_iff_mem_nhds.mp hg
  rw [nhds_pi] at hg
  obtain ⟨_,U,hU,hsub⟩ := Filter.mem_pi'.mp hg
  exact ⟨N,g,U,hU,fun v hv => hsub (show v ∈ _ from fun i _ => hv i)⟩

end
end TargetReconstruction.UniformOrder
