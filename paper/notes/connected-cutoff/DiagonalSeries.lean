import LocalDiagonal

/-! # One of two chiralities, or no insertion, at each distinct site

The generating sum counts each ordered physical sublist exactly once.
In particular the constant term is the empty bilinear product.
-/
namespace Paper.Occupied
noncomputable section
variable {N : ℕ+} {j : ℕ}

theorem mem_bilinearSublists (x : Fin j → Lattice N) (u : List (Lattice N × Bool)) :
    u ∈ bilinearSublists x ↔
      u.Sublist ((List.ofFn x).flatMap fun y => [(y,false),(y,true)]) ∧
      (u.map Prod.fst).Nodup := by
  rw [bilinearSublists,Finset.mem_filter,List.mem_toFinset,List.mem_sublists]

theorem bilinearSublists_range {x : Fin j → Lattice N} {u : List (Lattice N × Bool)}
    (h : u ∈ bilinearSublists x) {p : Lattice N × Bool} (hp : p ∈ u) :
    p.1 ∈ Set.range x := by
  have hs := ((mem_bilinearSublists x u).mp h).1.subset hp
  obtain ⟨y,hy,he⟩ := List.mem_flatMap.mp hs
  have hr : y ∈ Set.range x := List.mem_ofFn.mp hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl <;> exact hr

private theorem skip_or_keep {ι : Type} {a : ι} {u l : List ι} :
    u.Sublist (a :: l) ↔ u.Sublist l ∨ ∃ v, v.Sublist l ∧ a :: v = u := by
  constructor
  · intro h
    cases h with
    | cons _ h => exact Or.inl h
    | cons_cons _ h => exact Or.inr ⟨_,h,rfl⟩
  · rintro (h|⟨v,h,rfl⟩)
    · exact h.cons _
    · exact h.cons_cons _

variable (x : Fin (j+1) → Lattice N) (hx : Function.Injective x)

include hx in
private theorem tail_not_head {u : List (Lattice N × Bool)}
    (h : u ∈ bilinearSublists (fun i : Fin j => x i.succ)) :
    x 0 ∉ u.map Prod.fst := by
  intro he
  obtain ⟨p,hp,h0⟩ := List.mem_map.mp he
  obtain ⟨i,hi⟩ := bilinearSublists_range h hp
  exact i.succ_ne_zero (hx (hi.trans h0))

include hx

theorem bilinearSublists_succ :
    let t := bilinearSublists (fun i : Fin j => x i.succ)
    bilinearSublists x =
      t ∪ (t.image (List.cons (x 0,false)) ∪ t.image (List.cons (x 0,true))) := by
  intro t
  ext u
  rw [Finset.mem_union,Finset.mem_union,Finset.mem_image,Finset.mem_image,
    mem_bilinearSublists,List.ofFn_succ,List.flatMap_cons,List.cons_append,List.cons_append,
    List.nil_append]
  constructor
  · rintro ⟨hs,hd⟩
    rcases skip_or_keep.mp hs with hs|⟨v,hv,rfl⟩
    · rcases skip_or_keep.mp hs with hs|⟨v,hv,rfl⟩
      · exact Or.inl ((mem_bilinearSublists _ _).mpr ⟨hs,hd⟩)
      · rw [List.map_cons,List.nodup_cons] at hd
        exact Or.inr (Or.inr ⟨v,(mem_bilinearSublists _ _).mpr ⟨hv,hd.2⟩,rfl⟩)
    · rw [List.map_cons,List.nodup_cons] at hd
      rcases skip_or_keep.mp hv with hv|⟨w,hw,rfl⟩
      · exact Or.inr (Or.inl ⟨v,(mem_bilinearSublists _ _).mpr ⟨hv,hd.2⟩,rfl⟩)
      · exact (hd.1 (by simp)).elim
  · rintro (hu|⟨v,hv,rfl⟩|⟨v,hv,rfl⟩)
    · obtain ⟨hs,hd⟩ := (mem_bilinearSublists _ _).mp hu
      exact ⟨(hs.cons _).cons _,hd⟩
    · obtain ⟨hs,hd⟩ := (mem_bilinearSublists _ _).mp hv
      rw [List.map_cons,List.nodup_cons]
      exact ⟨(hs.cons _).cons_cons _,tail_not_head x hx hv,hd⟩
    · obtain ⟨hs,hd⟩ := (mem_bilinearSublists _ _).mp hv
      rw [List.map_cons,List.nodup_cons]
      exact ⟨(hs.cons_cons _).cons _,tail_not_head x hx hv,hd⟩

theorem bilinearSublists_sum_succ {M : Type*} [AddCommMonoid M]
    (f : List (Lattice N × Bool) → M) :
    let t := bilinearSublists (fun i : Fin j => x i.succ)
    ∑ u ∈ bilinearSublists x, f u =
      ∑ u ∈ t, (f u + (f ((x 0,false)::u) + f ((x 0,true)::u))) := by
  intro t
  have h₁ : Disjoint t (t.image (List.cons (x 0,false)) ∪ t.image (List.cons (x 0,true))) := by
    refine Finset.disjoint_left.mpr fun u hu hm => tail_not_head x hx hu ?_
    rcases Finset.mem_union.mp hm with hf|ht
    · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hf
      simp
    · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ht
      simp
  have h₂ : Disjoint (t.image (List.cons (x 0,false))) (t.image (List.cons (x 0,true))) := by
    refine Finset.disjoint_left.mpr fun u hf ht => ?_
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨w,_,he⟩ := Finset.mem_image.mp ht
    simp at he
  rw [bilinearSublists_succ x hx,Finset.sum_union h₁,Finset.sum_union h₂,
    Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2),
    Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
  simp only [Finset.sum_add_distrib]

end
end Paper.Occupied
