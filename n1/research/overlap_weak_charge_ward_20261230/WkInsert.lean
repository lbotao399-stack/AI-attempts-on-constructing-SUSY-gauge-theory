import GoT.Lib.Labels

/-!
# Compact field insertions and their reflected tests
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

theorem insert (V : T.L) (h : Test) (c : HasCompactSupport h)
    {v} (hv : v ∈ T.localVectors) : T.field V h v ∈ T.localVectors := by
  unfold Theory.localVectors at *
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l,hl,rfl⟩ := hu
    apply Submodule.subset_span
    refine ⟨(V,h)::l, ?_, rfl⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | e
    · exact c
    exact hl p e
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul a x _ b => rw [map_smul]; exact Submodule.smul_mem _ _ b

#print axioms WeakWard.insert
end WeakWard
