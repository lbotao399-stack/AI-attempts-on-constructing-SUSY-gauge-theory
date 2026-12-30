import SpcExtend

/-! A compact word may be approximated one letter at a time in every energy norm. -/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff SchwartzMap InnerProductSpace
open GoT GoT.Theory SpacetimeMixing MixedVacuum SectorValue
namespace SectorSeparable
variable {T : Theory} {s : Set T.L} {d : Set Test}

theorem append_field (T : Theory) (l : List (T.L × Test)) (V : T.L) (f : Test)
    (v : T.U.smooth) : word T (l ++ [(V,f)]) v = word T l (T.field V f v) := by
  simp [word, List.map_append, List.prod_append, Module.End.mul_apply]

theorem orbit (b : EnergyBound T) (hs : Submodule.span ℂ s = ⊤)
    (hd : ∀ f : Test, HasCompactSupport f → f ∈ closure d)
    (k : ℕ) (l : List (T.L × Test)) (c : CompactWord (T := T) l) (p : List (s × d)) :
    (T.U.energy k (word T (p.map fun z => (z.1.val,z.2.val)) (word T l T.Ω)) : T.H) ∈
      (Submodule.span ℂ (vectors T s d k)).topologicalClosure := by
  induction l generalizing p with
  | nil =>
    apply Submodule.le_topologicalClosure
    exact Submodule.subset_span (show _ ∈ vectors T s d k from ⟨p,rfl⟩)
  | cons a l ih =>
    refine extend (s := s) (d := d) b (p.map fun z => (z.1.val,z.2.val)) k (word T l T.Ω)
      _ (Submodule.isClosed_topologicalClosure _) ?_
      (show a.1 ∈ Submodule.span ℂ s from hs.symm ▸ Submodule.mem_top)
      (hd a.2 (c a (List.mem_cons_self ..)))
    intro V hV f hf
    have e := ih (fun z hz => c z (List.mem_cons_of_mem _ hz))
      (p ++ [(⟨V,hV⟩,⟨f,hf⟩)])
    rw [List.map_append, List.map_singleton] at e
    exact (by simpa only [append_field] using e)

theorem local_orbit (b : EnergyBound T) (hs : Submodule.span ℂ s = ⊤)
    (hd : ∀ f : Test, HasCompactSupport f → f ∈ closure d)
    (k : ℕ) (v : T.U.smooth) (hv : v ∈ T.localVectors) :
    (T.U.energy k v : T.H) ∈ (Submodule.span ℂ (vectors T s d k)).topologicalClosure := by
  unfold Theory.localVectors at hv
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨l,c,rfl⟩ := h
    exact orbit b hs hd k l c []
  | zero => simp
  | add x y _ _ i j =>
    rw [map_add,Submodule.coe_add]
    exact Submodule.add_mem _ i j
  | smul a x _ i =>
    rw [map_smul,Submodule.coe_smul]
    exact Submodule.smul_mem _ _ i

#print axioms SectorSeparable.append_field
#print axioms SectorSeparable.orbit
#print axioms SectorSeparable.local_orbit
end SectorSeparable
