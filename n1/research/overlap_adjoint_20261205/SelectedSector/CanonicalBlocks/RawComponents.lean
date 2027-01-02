import CanonicalBlocks.RawStable
import PhysicalKeys.Intersection

/-! The stable permutation preserves the complete vertex roster and its raw operator. Distinct components have disjoint full modes, including the coordinates which will disappear. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open ActualWickOrderedRecords851
variable {F S : Type} [DecidableEq F] [DecidableEq S]
    {c d : S → S → ℂ} {j : F × Bool ↪ S}
    (K : comparison c d j)

variable {I : Type} (w : I → List (F × Bool)) (even : ∀ i, Even (w i).length)

variable {J : Type} [DecidableEq J] (q : I → J)
    (ds : ∀ i z, q i ≠ q z → apart (w i) (w z))

include K even ds in
theorem raw_components (l : List I) (js : List J) (once : js.Nodup)
    (all : ∀ i ∈ l, q i ∈ js) :
    let r := (js.map (piece q l)).flatten
    r.Perm l ∧ rawOps c j (l.flatMap w) = rawOps c j (r.flatMap w) := by
  induction js generalizing l with
  | nil =>
    have e : l = [] := by
      cases l with
      | nil => rfl
      | cons i t => exact (List.not_mem_nil (all i List.mem_cons_self)).elim
    subst l
    exact ⟨.nil,rfl⟩
  | cons b js ih =>
    let f := fun i => decide (q i = b)
    let v := l.filter (fun i => !f i)
    have disj : ∀ i z, f i ≠ f z → apart (w i) (w z) :=
      fun i z d => ds i z fun e => d (by simp only [f,e])
    obtain ⟨free,once⟩ := List.nodup_cons.mp once
    have rem : ∀ i ∈ v, q i ∈ js := by
      intro i hi
      obtain ⟨hl,ne⟩ := List.mem_filter.mp hi
      exact (List.mem_cons.mp (all i hl)).resolve_left (by simpa [f] using ne)
    have part : js.map (piece q v) = js.map (piece q l) := by
      refine List.map_congr_left fun u hu => ?_
      exact piece_tail q l (show u ≠ b from fun e => free (e ▸ hu))
    have e := ih v once rem
    rw [part] at e
    obtain ⟨perm,rop⟩ := e
    change ((l.filter f) ++ (js.map (piece q l)).flatten).Perm l ∧ _
    refine ⟨(perm.append_left (l.filter f)).trans (List.filter_append_perm f l),?_⟩
    change _ = rawOps c j (((l.filter f) ++ (js.map (piece q l)).flatten).flatMap w)
    rw [raw_stable K w even f disj,List.flatMap_append,raw_append]
    exact congrArg (rawOps c j ((l.filter f).flatMap w) * ·) rop

omit [DecidableEq F] in
include ds in
theorem disjoint_components (l : List I) (js : List J) (once : js.Nodup) :
    ((js.map (piece q l)).map (fun u => u.flatMap w)).Pairwise apart := by
  rw [List.pairwise_map,List.pairwise_map]
  refine (List.nodup_iff_pairwise_ne.mp once).imp ?_
  intro b z ne t ht y hy
  obtain ⟨i,hi,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨v,hv,hy⟩ := List.mem_flatMap.mp hy
  have qi : q i = b := of_decide_eq_true (List.mem_filter.mp hi).2
  have qv : q v = z := of_decide_eq_true (List.mem_filter.mp hv).2
  exact ds i v (by rwa [qi,qv]) t ht y hy

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.raw_components
#print axioms XuGap.CanonicalBlocks.disjoint_components
