import ActualHardTwoMarks

/-! # Cells of the lattice, transport inside a cell, and a Poincaré inequality

The lattice is divided into cells of side `b`. The base point of a cell has the smallest coordinates. A field whose covariant differences
and whose cell averages are small is small. The constant depends only on `b`, not on the gauge field. -/
set_option linter.unusedSectionVars false
namespace Paper
noncomputable section
variable {N : ℕ+}

/-- The position of `x` inside its cell. -/
def offset (b : ℕ) (x : Lattice N) (i : Fin 4) : ℕ := (x i).val%b
/-- The site of the cell of `x` whose coordinates agree with those of `x` in the directions before `m` and are smallest in the others. -/
def corner (b : ℕ) (x : Lattice N) (m : ℕ) : Lattice N := fun i => if i.val< m then x i else x i-(offset b x i : ZMod N.val)
/-- The point `d` of a cell, relative to the base point. -/
def cellPoint {b : ℕ} (d : Fin 4 → Fin b) : Lattice N := fun i => ((d i).val : ZMod N.val)
section
variable {G H : Type*} [Group G] [Group H]
/-- The product of `k` links in direction `i`, starting at `x`. -/
def line (W : Lattice N × Fin 4 → G) (x : Lattice N) (i : Fin 4) : ℕ → G
  | 0 => 1
  | k+1 => line W x i k*W (x+k • unitStep i,i)
/-- The transport from the base point of the cell to `x`: first along direction `0`, then `1`, `2`, `3`. -/
def frame (b : ℕ) (W : Lattice N × Fin 4 → G) (x : Lattice N) : G :=
  line W (corner b x 0) 0 (offset b x 0)*line W (corner b x 1) 1 (offset b x 1)*line W (corner b x 2) 2 (offset b x 2)*line W (corner b x 3) 3 (offset b x 3)
lemma line_map (f : G →* H) (W : Lattice N × Fin 4 → G) (x i) : ∀ k, line (fun e => f (W e)) x i k=f (line W x i k)
  | 0 => (map_one f).symm
  | k+1 => by rw [line,line,line_map f W x i k,map_mul]
lemma frame_map (b : ℕ) (f : G →* H) (W : Lattice N × Fin 4 → G) (x) : frame b (fun e => f (W e)) x=f (frame b W x) := by
  simp only [frame,line_map,map_mul]
end

section
variable {b : ℕ} (hb : 0<b) (hN : b ∣ N.val)
include hb hN
lemma offset_lt (x : Lattice N) (i) : offset b x i<b := Nat.mod_lt _ hb
lemma offset_step (x : Lattice N) (i) : offset b (x+unitStep i) i=(offset b x i+1)%b := by
  haveI : NeZero N.val := ⟨N.pos.ne'⟩
  unfold offset
  have e : (x+unitStep i : Lattice N) i=x i+((1:ℕ):ZMod N.val) := by change x i+(unitStep i : Lattice N) i=_; simp [unitStep]
  rw [e,ZMod.val_add,ZMod.val_natCast,Nat.mod_mod_of_dvd _ hN,Nat.add_mod,Nat.mod_mod_of_dvd _ hN,Nat.add_mod (_%b) 1,Nat.mod_mod]
omit hb hN in
lemma offset_other (x : Lattice N) {i j : Fin 4} (h : j ≠ i) : offset b (x+unitStep i) j=offset b x j := by
  have e : (x+unitStep i : Lattice N) j=x j := by change x j+(unitStep i : Lattice N) j=_; simp [unitStep,h]
  unfold offset; rw [e]
lemma offset_next (x : Lattice N) (i) (h : offset b x i+1<b) : offset b (x+unitStep i) i=offset b x i+1 := by
  rw [offset_step hb hN,Nat.mod_eq_of_lt h]
lemma offset_prev (x : Lattice N) (i) (h : offset b x i ≠ 0) : offset b (x-unitStep i) i+1=offset b x i ∧ offset b (x-unitStep i) i+1<b := by
  have a := offset_step hb hN (x-unitStep i) i
  have c := offset_lt hb hN (x-unitStep i) i
  have l := offset_lt hb hN x i
  rw [sub_add_cancel] at a
  rcases Nat.lt_or_ge (offset b (x-unitStep i) i+1) b with k | k
  · rw [Nat.mod_eq_of_lt k] at a; omega
  · have : offset b (x-unitStep i) i+1=b := by omega
    rw [this,Nat.mod_self] at a; exact absurd a h
lemma corner_step (x : Lattice N) (i : Fin 4) (h : offset b x i+1<b) (m : ℕ) (hm : m ≤ i.val) : corner b (x+unitStep i) m=corner b x m := by
  funext j
  unfold corner
  by_cases k : j=i
  · subst k
    rw [if_neg (by omega),if_neg (by omega),offset_next hb hN x j h]
    change x j+(unitStep j : Lattice N) j-_=_
    simp [unitStep]
  · rw [offset_other x k]
    have e : (x+unitStep i : Lattice N) j=x j := by change x j+(unitStep i : Lattice N) j=_; simp [unitStep,k]
    rw [e]
omit hb hN in
lemma corner_end (x : Lattice N) (i : Fin 4) (h : ∀ j, i<j → offset b x j=0) : corner b x i.val+offset b x i • unitStep i=x := by
  funext j
  change corner b x i.val j+(offset b x i • (unitStep i : Lattice N)) j=x j
  have e : (offset b x i • (unitStep i : Lattice N)) j=if j=i then (offset b x i : ZMod N.val) else 0 := by
    change offset b x i • (unitStep i : Lattice N) j=_
    by_cases k : j=i <;> simp [unitStep,k]
  rw [e]; unfold corner
  rcases lt_trichotomy j i with k | k | k
  · rw [if_pos (by omega),if_neg k.ne,add_zero]
  · subst k; simp
  · rw [if_neg (by omega),if_neg k.ne',h j k]; simp
/-- The links of the tree in the cell: the walk that defines the frame ends with such a link. -/
def TreeLink (b : ℕ) (x : Lattice N) (i : Fin 4) : Prop := offset b x i+1<b ∧ ∀ j, i<j → offset b x j=0
lemma frame_tree {G : Type*} [Group G] (W : Lattice N × Fin 4 → G) (x : Lattice N) (i) (h : TreeLink b x i) : frame b W (x+unitStep i)=frame b W x*W (x,i) := by
  obtain ⟨h,z⟩ := h
  have l : ∀ m : Fin 4, line W (corner b (x+unitStep i) m.val) m (offset b (x+unitStep i) m)=
      line W (corner b x m.val) m (offset b x m)*(if m=i then W (x,i) else 1) := fun m => by
    rcases lt_trichotomy m i with k | k | k
    · rw [corner_step hb hN x i h m.val (by omega),offset_other x k.ne,if_neg k.ne,mul_one]
    · subst k
      rw [corner_step hb hN x m h m.val le_rfl,offset_next hb hN x m h,if_pos rfl,line,corner_end x m z]
    · rw [offset_other x k.ne',z m k,if_neg k.ne',mul_one]; rfl
  have l0 := l 0; have l1 := l 1; have l2 := l 2; have l3 := l 3
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 4).val=3 from rfl] at l0 l1 l2 l3
  unfold frame
  rw [l0,l1,l2,l3]
  have zz : ∀ m : Fin 4, i< m → line W (corner b x m.val) m (offset b x m)=1 := fun m k => by rw [z m k]; rfl
  have z1 := zz 1; have z2 := zz 2; have z3 := zz 3
  simp only [Fin.val_one,Fin.val_two,show (3:Fin 4).val=3 from rfl] at z1 z2 z3
  fin_cases i
  · rw [z1 (by decide),z2 (by decide),z3 (by decide)]; simp
  · rw [z2 (by decide),z3 (by decide)]; simp [mul_assoc]
  · rw [z3 (by decide)]; simp [mul_assoc]
  · simp [mul_assoc]
omit hb hN in
lemma frame_base {G : Type*} [Group G] (W : Lattice N × Fin 4 → G) (x : Lattice N) (h : ∀ i, offset b x i=0) : frame b W x=1 := by
  unfold frame; simp [h,line]
lemma base_offset (x : Lattice N) : ∀ i, offset b (corner b x 0) i=0 := fun i => by
  haveI : NeZero N.val := ⟨N.pos.ne'⟩
  change (if i.val<0 then x i else x i-(((x i).val%b : ℕ) : ZMod N.val)).val%b=0
  rw [if_neg (by omega)]
  have e : x i-(((x i).val%b : ℕ) : ZMod N.val)=((b*((x i).val/b) : ℕ) : ZMod N.val) := by
    rw [sub_eq_iff_eq_add,← Nat.cast_add,Nat.div_add_mod,ZMod.natCast_zmod_val]
  rw [e,ZMod.val_natCast,Nat.mod_mod_of_dvd _ hN,Nat.mul_mod_right]
omit hN in
lemma base_add (x : Lattice N) : x=corner b x 0+cellPoint fun i => ⟨offset b x i,Nat.mod_lt _ hb⟩ := by
  funext i
  change x i=corner b x 0 i+((offset b x i : ℕ) : ZMod N.val)
  unfold corner; simp
end


end
end Paper
