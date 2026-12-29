import SmoothOperators
import LocalTwist

/-!
# Ordered smeared products preserve the vacuum core under either charge
-/
noncomputable section
open GoT
namespace LocalCharge
variable {T : Theory}

/-- Multiply by one compactly smeared field on the original local span. -/
theorem field_local (V : T.L) (f : Test) (hf : HasCompactSupport f)
    {v} (hv : v ∈ T.localVectors) : T.field V f v ∈ T.localVectors := by
  unfold Theory.localVectors at *
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l,hl,rfl⟩ := hu
    apply Submodule.subset_span
    refine ⟨(V,f)::l, ?_, rfl⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · exact hf
    exact hl p h
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul c x _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a

theorem vacuum_local (T : Theory) : T.Ω ∈ T.localVectors :=
  Submodule.subset_span ⟨[], by simp, rfl⟩

theorem charge_local (h : Rules T) (q : Row) {v} (hv : v ∈ T.localVectors) :
    charge T q v ∈ T.localVectors := by
  unfold Theory.localVectors at hv
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l,hl,rfl⟩ := hu
    induction l with
    | nil => rw [List.map_nil, List.prod_nil, Module.End.one_apply, row_vacuum h]; exact Submodule.zero_mem _
    | cons p l ih =>
      have tail := fun x hx => hl x (List.mem_cons_of_mem p hx)
      have gen : (l.map fun z => T.field z.1 z.2).prod T.Ω ∈ T.localVectors :=
        Submodule.subset_span ⟨l, tail, rfl⟩
      have first := hl p List.mem_cons_self
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply,
        ← Module.End.mul_apply, row_shift h, LinearMap.add_apply, Module.End.mul_apply]
      exact Submodule.add_mem _ (field_local _ _ first gen) (field_local _ _ first (ih tail))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul c x _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a

#print axioms LocalCharge.field_local
#print axioms LocalCharge.vacuum_local
#print axioms LocalCharge.charge_local
end LocalCharge
