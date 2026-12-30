import ChVPoints

/-! The closed real-time local subspace, prior to any cyclicity assertion. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory
namespace EuclideanTotal

def space (T : Theory) : Submodule ℂ T.H :=
  (T.localVectors.map T.U.smooth.subtype).topologicalClosure

theorem closed (T : Theory) : IsClosed (space T : Set T.H) :=
  Submodule.isClosed_topologicalClosure _

theorem vacuum (T : Theory) : (T.Ω : T.H) ∈ space T := by
  apply Submodule.le_topologicalClosure
  exact ⟨T.Ω,Submodule.subset_span ⟨[],by simp,rfl⟩,rfl⟩

theorem local_field {T : Theory} (V : T.L) (f : Test) (hf : HasCompactSupport f)
    {v} (hv : v ∈ T.localVectors) : T.field V f v ∈ T.localVectors := by
  unfold Theory.localVectors at *
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l,hl,rfl⟩ := hu
    refine Submodule.subset_span ⟨(V,f)::l,?_,rfl⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · exact hf
    exact hl p h
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul c x _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a

#print axioms EuclideanTotal.space
#print axioms EuclideanTotal.closed
#print axioms EuclideanTotal.vacuum
#print axioms EuclideanTotal.local_field
end EuclideanTotal
