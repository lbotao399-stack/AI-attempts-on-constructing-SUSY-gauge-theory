import TargetUniformOrder.Jets

/-! Compact closure for one restricted derivative in the supremum metric. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {K : Set X} [CompactSpace K] {s : Orders}

def coord (K : Set X) [CompactSpace K] (i : s) (f : TestSpace X) :
    BoundedContinuousFunction K (Values X i.val.2) :=
  BoundedContinuousFunction.mkOfCompact (jet K f i.val.2)

theorem coord_compact [FiniteDimensional ℝ X] (T : Set (TestSpace X)) (i : s)
    (hT : ∀ f ∈ T, gauge (extra s) f ≤ 1) :
    IsCompact (closure (coord K i '' T)) := by
  letI := jet_proper (X := X) i.val.2
  apply BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall 0 1) (isCompact_closedBall _ _)
  · rintro _ x ⟨f,hf,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (jet_control i (hT f hf)).1 x.val
  · apply UniformEquicontinuous.equicontinuous
    refine Metric.uniformEquicontinuous_iff.mpr fun ε hε =>
      ⟨ε,hε,fun x y hxy => ?_⟩
    rintro ⟨_,f,hf,rfl⟩
    have h := (jet_control i (hT f hf)).2.dist_le_mul x.val y.val
    rw [NNReal.coe_one,one_mul] at h
    exact lt_of_le_of_lt h hxy

def bank (K : Set X) [CompactSpace K] (s : Orders) (f : TestSpace X) :=
  fun i : s => coord K i f

theorem bounded_bank [FiniteDimensional ℝ X] (T : Set (TestSpace X))
    (hT : ∀ f ∈ T, gauge (extra s) f ≤ 1) :
    TotallyBounded (bank K s '' T) := by
  have ht := isCompact_univ_pi (fun i : s => coord_compact (K := K) T i hT)
  refine ht.totallyBounded.subset ?_
  rintro _ ⟨f,hf,rfl⟩ i _
  exact subset_closure (mem_image_of_mem _ hf)

end
end TargetReconstruction.UniformOrder
