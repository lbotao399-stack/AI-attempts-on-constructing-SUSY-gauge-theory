import SectorClient

/- Count the actual assignment type in the assembled port, with a
   duplicate-free exhaustive list. No Fintype or counting axiom. -/
set_option autoImplicit false
namespace Port1655

section
variable {I V : Type} [DecidableEq I]
def place (i : I) (v : V) (f : I → V) : I → V := fun j => if j = i then v else f j
def words (v : V) (alphabet : List V) : List I → List (I → V)
  | [] => [fun _ => v]
  | i :: is => alphabet.flatMap (fun t => (words v alphabet is).map (place i t))

theorem size (v : V) (a : List V) (s : List I) :
    (words v a s).length = a.length ^ s.length := by
  induction s with
  | nil => simp [words]
  | cons i s ih =>
      simp only [words, List.length_flatMap, List.length_map, ih, List.map_const',
        List.sum_replicate_nat, List.length_cons, Nat.pow_succ, Nat.mul_comm]

theorem untouched (v : V) (a : List V) (s : List I) (i : I) (h : i ∉ s)
    {f : I → V} (hf : f ∈ words v a s) : f i = v := by
  induction s generalizing f with
  | nil => rw [words,List.mem_singleton] at hf; rw [hf]
  | cons j s ih =>
      rw [words,List.mem_flatMap] at hf
      obtain ⟨w,_,e⟩ := hf
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp e
      have hx : i ≠ j ∧ i ∉ s := by simpa using h
      simp [place,hx.1,ih hx.2 hg]

theorem complete (v : V) (a : List V) (ha : ∀ t, t ∈ a) (s : List I)
    (f : I → V) : ∃ g ∈ words v a s, ∀ i ∈ s, g i = f i := by
  induction s with
  | nil => exact ⟨fun _ => v,by simp [words],by simp⟩
  | cons j s ih =>
      obtain ⟨g,hg,e⟩ := ih
      refine ⟨place j (f j) g, List.mem_flatMap.mpr ⟨f j, ha _, List.mem_map.mpr ⟨g,hg,rfl⟩⟩,?_⟩
      intro i hi
      by_cases h : i = j
      · simp [place,h]
      · exact (if_neg h).trans (e i ((List.mem_cons.mp hi).resolve_left h))

theorem exhaustive (v : V) (a : List V) (ha : ∀ t, t ∈ a) (s : List I)
    (hs : ∀ i, i ∈ s) (f : I → V) : f ∈ words v a s := by
  obtain ⟨g,hg,e⟩ := complete v a ha s f
  rw [← show g = f from funext (fun i => e i (hs i))]
  exact hg

theorem unique (v : V) (a : List V) (ha : a.Nodup) (s : List I) (hs : s.Nodup) :
    (words v a s).Nodup := by
  induction s with
  | nil => simp [words]
  | cons i s ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp hs
      rw [words]
      apply List.pairwise_flatMap.mpr
      constructor
      · intro t _
        apply List.pairwise_map.mpr
        refine List.Pairwise.imp_of_mem ?_ (ih tail)
        intro f g hf hg ne eq
        apply ne
        funext j
        by_cases h : j = i
        · subst j
          exact (untouched v a s i fresh hf).trans (untouched v a s i fresh hg).symm
        · simpa [place,h] using congrFun eq j
      · apply List.Pairwise.imp _ ha
        intro t u ne x hx y hy eq
        obtain ⟨f,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨g,_,rfl⟩ := List.mem_map.mp hy
        apply ne
        simpa [place] using congrFun eq i
end

def indices (n : Nat) := List.ofFn (fun i : Fin n => i)
theorem in_indices (n : Nat) (i : Fin n) : i ∈ indices n := List.mem_ofFn.mpr ⟨i,rfl⟩
theorem unique_indices (n : Nat) : (indices n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  unfold indices at eq
  rw [List.getElem_ofFn,List.getElem_ofFn] at eq
  exact (Nat.ne_of_lt lt) (congrArg Fin.val eq)

def flags : List (Bool × Label) := [(false,0),(false,1),(true,0),(true,1)]
theorem bank_size (L : Nat) (positive : 0 < L) :
    ∃ bs : List (Bank (Fin 3 → Fin L)), bs.Nodup ∧ (∀ b, b ∈ bs) ∧
      bs.length = 4^(L^3) ∧ bs.length < 10^(L^3) := by
  classical
  let p : Fin L := ⟨0,positive⟩
  let points := words p (indices L) (indices 3)
  have pAll : ∀ t, t ∈ points := exhaustive p _ (in_indices L) _ (in_indices 3)
  have pOnce : points.Nodup := unique p _ (unique_indices L) _ (unique_indices 3)
  let bs := words (false,(0:Label)) flags points
  have h : bs.length = 4^(L^3) := by simp [bs,points,size,indices,flags]
  exact ⟨bs, unique _ _ (by decide) _ pOnce,
    exhaustive _ flags (by rintro ⟨b,i⟩; cases b <;> revert i <;> decide) _ pAll, h, h ▸ bankC_obstruction L positive⟩

#print axioms size
#print axioms untouched
#print axioms complete
#print axioms exhaustive
#print axioms unique
#print axioms in_indices
#print axioms unique_indices
#print axioms bank_size
end Port1655
