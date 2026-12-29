import MeasureBound

/-!
# Simple multipliers on vector measures via the finite value partition
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace E07.Review
variable {W V : Type} [MeasurableSpace W] [NormedAddCommGroup V]

variable [NormedSpace ℂ V]

def simpleAction (m : VectorMeasure W V) (f : SimpleFunc W ℂ) : VectorMeasure W V :=
  ∑ z ∈ f.range, z • m.restrict (f ⁻¹' {z})

theorem simpleAction_apply (m : VectorMeasure W V) (f : SimpleFunc W ℂ)
    {E : Set W} (he : MeasurableSet E) :
    simpleAction m f E = ∑ z ∈ f.range, z • m (E ∩ f ⁻¹' {z}) := by
  classical
  have split (s : Finset ℂ) :
      (∑ z ∈ s, z • m.restrict (f ⁻¹' {z})) E = ∑ z ∈ s, z • m (E ∩ f ⁻¹' {z}) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert z s hz ih =>
      rw [Finset.sum_insert hz,Finset.sum_insert hz,VectorMeasure.add_apply,
        VectorMeasure.smul_apply,m.restrict_apply (f.measurableSet_fiber z) he,ih]
  exact split f.range

omit [NormedSpace ℂ V] in
theorem sum_fibres (m : VectorMeasure W V) (f : SimpleFunc W ℂ)
    {E : Set W} (he : MeasurableSet E) :
    ∑ z ∈ f.range, m (E ∩ f ⁻¹' {z}) = m E := by
  have hd : (f.range : Set ℂ).Pairwise
      (Function.onFun Disjoint (fun z => E ∩ f ⁻¹' {z})) := by
    intro a _ b _ h
    exact Set.disjoint_left.mpr fun _ ha hb => h
      ((show f _ = a from ha.2).symm.trans (show f _ = b from hb.2))
  have eq : (⋃ z ∈ f.range, E ∩ f ⁻¹' {z}) = E := by
    ext w
    simp only [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff]
    exact ⟨fun ⟨_,_,h,_⟩ => h,fun h => ⟨f w,SimpleFunc.mem_range.mpr ⟨w,rfl⟩,h,rfl⟩⟩
  exact (sum_cells m f.range _ (fun z _ => he.inter (f.measurableSet_fiber z)) hd).trans
    (congrArg m eq)

#print axioms E07.Review.simpleAction
#print axioms E07.Review.simpleAction_apply
#print axioms E07.Review.sum_fibres
end E07.Review
