import XuGap.ActualSU2HaarU01
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Action
namespace XuGap.ActualRepairOrbitMeasureDec30
noncomputable section
open Set MeasureTheory
variable {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [Countable ι]

/-- A measurable selector invariant under every member of the chosen
family permits its corresponding measure-preserving map to be chosen
depending on the actual input. All branches use the same measure. -/
theorem invariant_partition_preserving
    (μ : Measure α) (F : ι → α → α) (k : α → ι)
    (hk : Measurable k) (hF : ∀ i, MeasurePreserving (F i) μ μ)
    (hinv : ∀ i x, k (F i x) = k x) :
    MeasurePreserving (fun x => F (k x) x) μ μ := by
  let T : α → α := fun x => F (k x) x
  have hpre (s : Set α) :
      T ⁻¹' s = ⋃ i, (F i) ⁻¹' (s ∩ k ⁻¹' {i}) := by
    ext x
    simp only [T, mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, hinv]
    constructor
    · intro h
      exact ⟨k x,h,rfl⟩
    · rintro ⟨i,hi,hix⟩
      simpa only [hix] using hi
  have hm : Measurable T := by
    intro s hs
    rw [hpre]
    exact MeasurableSet.iUnion fun i =>
      (hs.inter ((measurableSet_singleton i).preimage hk)).preimage (hF i).measurable
  refine ⟨hm, Measure.ext ?_⟩
  intro s hs
  rw [Measure.map_apply hm hs, hpre]
  have hd : Pairwise (Function.onFun Disjoint (fun i => (F i) ⁻¹' (s ∩ k ⁻¹' {i}))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    have hix : k (F i x)=i := hi.2
    have hjx : k (F j x)=j := hj.2
    rw [hinv] at hix hjx
    exact hij (hix.symm.trans hjx)
  have hsd : Pairwise (Function.onFun Disjoint (fun i => s ∩ k ⁻¹' {i})) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact hij ((show k x=i from hi.2).symm.trans (show k x=j from hj.2))
  have hsUnion : s = ⋃ i, s ∩ k ⁻¹' {i} := by
    ext x
    simp only [mem_iUnion,mem_inter_iff,mem_preimage,mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨k x,hx,rfl⟩
    · rintro ⟨i,hi,_⟩
      exact hi
  rw [measure_iUnion hd (fun i =>
    (hs.inter ((measurableSet_singleton i).preimage hk)).preimage (hF i).measurable)]
  calc
    _ = ∑' i, μ (s ∩ k ⁻¹' {i}) := by
      apply tsum_congr
      intro i
      exact (hF i).measure_preimage (hs.inter ((measurableSet_singleton i).preimage hk)).nullMeasurableSet
    _ = μ (⋃ i, s ∩ k ⁻¹' {i}) := (measure_iUnion hsd (fun i=>hs.inter ((measurableSet_singleton i).preimage hk))).symm
    _ = μ s := congrArg μ hsUnion.symm
end
end XuGap.ActualRepairOrbitMeasureDec30
#print axioms XuGap.ActualRepairOrbitMeasureDec30.invariant_partition_preserving
