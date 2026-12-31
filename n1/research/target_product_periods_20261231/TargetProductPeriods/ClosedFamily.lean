import TargetProductPeriods.Change
import TargetProductPeriods.ApproxDisk

/-! Baire slices require only an eventual inner limit for each individual tuple. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {k : ℕ} {D : Box k} {A : ArrayForm (Sites k)} {s : Fin k → Orders}

theorem closed_disk (h : Separated D) {m : ℕ} (p : ProductTail A D s m) (C : ℝ) :
    IsClosed {u : Inputs D | Disk (rowSamples A m (vals u)) C} := by
  apply isClosed_of_closure_subset
  intro u hu
  refine disk_of_approx fun ε hε => ?_
  have hv := p.near h u (half_pos hε)
  obtain ⟨v,hv',z,hz,hb⟩ := mem_closure_iff_nhds.mp hu _ hv
  refine ⟨z,hb,?_⟩
  filter_upwards [hv',Metric.tendsto_nhds.mp hz _ (half_pos hε)] with n hn hn'
  exact (dist_triangle _ (rowSamples A m (vals v) n) z).trans_lt (by linarith)

def family (A : ArrayForm (Sites k)) (D : Box k) (s : Fin k → Orders) (N : ℕ) :
    Set (Inputs D) :=
  {u | ∀ m ≥ N, ProductTail A D s m → Disk (rowSamples A m (vals u)) N}

theorem closed_family (h : Separated D) (N : ℕ) : IsClosed (family A D s N) := by
  simp only [family,setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun hm =>
    closed_disk h hm N

theorem family_ball (h : Separated D)
    (P : ∀ u, InBox u D → ∃ z, ReadsTo A u z) (s : Fin k → Orders) :
    ∃ N : ℕ, (interior (family A D s N)).Nonempty := by
  letI : (𝓤 (TestSpace Space)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  letI := test_complete Space
  letI : ∀ i, CompleteSpace (testsOn (D i)) :=
    fun i => (closed_tests (h.compact i).isClosed).isComplete.completeSpace_coe
  letI : Nonempty (Inputs D) := ⟨fun i => ⟨0,support_zero _⟩⟩
  apply nonempty_interior_of_iUnion_of_closed (closed_family h)
  refine eq_univ_of_forall fun u => ?_
  obtain ⟨_,hu⟩ := P (vals u) (fun i => (u i).property)
  obtain ⟨N,hN⟩ := hu.tail
  exact mem_iUnion.mpr ⟨N,fun m hm _ => hN m hm⟩

end
end TargetReconstruction.UniformOrder
