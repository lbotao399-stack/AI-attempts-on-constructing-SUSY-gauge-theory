import Paper.Kernel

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

/-! ## Square summable functions -/
/-- The square root of the sum of the squares. -/
def ell (f : Lattice N → ℝ) : ℝ := ‖WithLp.toLp 2 f‖
instance : NeZero N.val := ⟨N.pos.ne'⟩
lemma ell_sq (f : Lattice N → ℝ) : ell f^2=∑ x, f x^2 := by simp [ell,EuclideanSpace.norm_sq_eq]
lemma ell_nonneg (f : Lattice N → ℝ) : 0 ≤ ell f := norm_nonneg _
lemma ell_mono {f g : Lattice N → ℝ} (h0 : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) : ell f ≤ ell g := by
  refine le_of_sq_le_sq ?_ (ell_nonneg _)
  rw [ell_sq,ell_sq]
  exact Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (h0 x) (h x) 2
lemma ell_add (f g : Lattice N → ℝ) : ell (fun x => f x+g x) ≤ ell f+ell g := norm_add_le (WithLp.toLp 2 f) (WithLp.toLp 2 g)
lemma ell_mul (c : ℝ) (hc : 0 ≤ c) (f : Lattice N → ℝ) : ell (fun x => c*f x)=c*ell f := by
  have := norm_smul c (WithLp.toLp 2 f); rw [Real.norm_eq_abs,abs_of_nonneg hc] at this; exact this
lemma ell_sum {ι : Type*} (s : Finset ι) (f : ι → Lattice N → ℝ) : ell (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, ell (f i) := by
  have := norm_sum_le s fun i => WithLp.toLp 2 (f i)
  refine le_trans (le_of_eq ?_) this
  unfold ell; congr 1
  ext x; simp
lemma ell_shift (f : Lattice N → ℝ) (v : Lattice N) : ell (fun x => f (x+v))=ell f := by
  have : ell (fun x => f (x+v))^2=ell f^2 := by
    rw [ell_sq,ell_sq]; exact Equiv.sum_comp (Equiv.addRight v) (fun x => f x^2)
  exact (pow_left_inj₀ (ell_nonneg _) (ell_nonneg _) two_ne_zero).mp this
lemma ell_const_zero : ell (fun _ : Lattice N => 0)=0 := by
  have := ell_sq (fun _ : Lattice N => (0:ℝ)); simpa using this
/-! ## Bounds along the tree -/
open Classical in
/-- The part of `f` on the sites whose position is zero in the directions from `m` on, except that it may be up to `k` in direction `m`. -/
def slab (b m k : ℕ) (f : Lattice N → ℝ) (x : Lattice N) : ℝ :=
  if ∀ j : Fin 4, (m < j.val → offset b x j=0) ∧ (j.val=m → offset b x j ≤ k) then f x else 0
lemma slab_le {b m k : ℕ} {f : Lattice N → ℝ} (h : ∀ x, 0 ≤ f x) (x) : 0 ≤ slab b m k f x ∧ slab b m k f x ≤ f x := by
  unfold slab; split_ifs <;> simp [h]
/-- A function that changes little along the links of the tree and is small where the tree starts is small. -/
lemma sweep {b : ℕ} (hb : 0<b) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ+), b ∣ N.val → ∀ δ g : Lattice N → ℝ, (∀ x, 0 ≤ δ x) → (∀ x, 0 ≤ g x) →
    (∀ x, (∀ j : Fin 4, m ≤ j.val → offset b x j=0) → δ x ≤ g x) →
    (∀ x i, m ≤ i.val → TreeLink b x i → δ (x+unitStep i) ≤ δ x+g x) → ell δ ≤ C*ell g := by
  have key : ∀ n : ℕ, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ+), b ∣ N.val → ∀ δ g : Lattice N → ℝ, (∀ x, 0 ≤ δ x) → (∀ x, 0 ≤ g x) →
      (∀ x, (∀ j : Fin 4, m ≤ j.val → offset b x j=0) → δ x ≤ g x) →
      (∀ x i, m ≤ i.val → TreeLink b x i → δ (x+unitStep i) ≤ δ x+g x) → ell (slab b (m+n) k δ) ≤ C*ell g := by
    have start : ∀ n : ℕ, (n=0 ∨ ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ+), b ∣ N.val → ∀ δ g : Lattice N → ℝ, (∀ x, 0 ≤ δ x) → (∀ x, 0 ≤ g x) →
        (∀ x, (∀ j : Fin 4, m ≤ j.val → offset b x j=0) → δ x ≤ g x) →
        (∀ x i, m ≤ i.val → TreeLink b x i → δ (x+unitStep i) ≤ δ x+g x) → ell (slab b (m+n-1) b δ) ≤ C*ell g) →
        ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ+), b ∣ N.val → ∀ δ g : Lattice N → ℝ, (∀ x, 0 ≤ δ x) → (∀ x, 0 ≤ g x) →
        (∀ x, (∀ j : Fin 4, m ≤ j.val → offset b x j=0) → δ x ≤ g x) →
        (∀ x i, m ≤ i.val → TreeLink b x i → δ (x+unitStep i) ≤ δ x+g x) → ell (slab b (m+n) k δ) ≤ C*ell g := by
      intro n hn k
      induction k with
      | zero =>
        rcases hn with hn | ⟨C,C0,H⟩
        · subst hn
          refine ⟨1,zero_le_one,fun N hN δ g d0 g0 h1 h2 => ?_⟩
          rw [one_mul]; refine ell_mono (fun x => (slab_le d0 x).1) fun x => ?_
          unfold slab; split_ifs with c
          · refine h1 x fun j hj => ?_
            rcases hj.lt_or_eq with e | e
            · exact (c j).1 e
            · exact Nat.le_zero.mp ((c j).2 e.symm)
          · exact g0 x
        · by_cases n0 : n=0
          · subst n0
            refine ⟨1,zero_le_one,fun N hN δ g d0 g0 h1 h2 => ?_⟩
            rw [one_mul]; refine ell_mono (fun x => (slab_le d0 x).1) fun x => ?_
            unfold slab; split_ifs with c
            · refine h1 x fun j hj => ?_
              rcases hj.lt_or_eq with e | e
              · exact (c j).1 e
              · exact Nat.le_zero.mp ((c j).2 e.symm)
            · exact g0 x
          refine ⟨C,C0,fun N hN δ g d0 g0 h1 h2 => (ell_mono (fun x => (slab_le d0 x).1) fun x => ?_).trans (H N hN δ g d0 g0 h1 h2)⟩
          unfold slab; split_ifs with c d d
          · exact le_rfl
          · refine absurd (fun j => ⟨fun e => ?_,fun _ => (offset_lt hb hN x j).le⟩) d
            rcases (show m+n ≤ j.val by omega).lt_or_eq with e | e
            · exact (c j).1 e
            · exact Nat.le_zero.mp ((c j).2 e.symm)
          · exact d0 x
          · exact le_rfl
      | succ k ih =>
        obtain ⟨C,C0,H⟩ := ih
        refine ⟨2*C+1,by positivity,fun N hN δ g d0 g0 h1 h2 => ?_⟩
        have h := H N hN δ g d0 g0 h1 h2
        by_cases u : m+n<4
        · set i : Fin 4 := ⟨m+n,u⟩
          have p : ∀ x, slab b (m+n) (k+1) δ x ≤ slab b (m+n) k δ x+(slab b (m+n) k δ (x+(-unitStep i))+g (x+(-unitStep i))) := fun x => by
            by_cases c : ∀ j : Fin 4, (m+n < j.val → offset b x j=0) ∧ (j.val=m+n → offset b x j ≤ k+1)
            · by_cases d : offset b x i ≤ k
              · have c' : ∀ j : Fin 4, (m+n < j.val → offset b x j=0) ∧ (j.val=m+n → offset b x j ≤ k) := fun j =>
                  ⟨(c j).1,fun e => by rw [show j=i from Fin.ext e]; exact d⟩
                have : slab b (m+n) (k+1) δ x=slab b (m+n) k δ x := by unfold slab; rw [if_pos c,if_pos c']
                rw [this]; exact le_add_of_nonneg_right (add_nonneg (slab_le d0 _).1 (g0 _))
              · have e : offset b x i=k+1 := le_antisymm ((c i).2 rfl) (by omega)
                obtain ⟨e1,e2⟩ := offset_prev hb hN x i (by omega)
                have o : ∀ j : Fin 4, j ≠ i → offset b (x-unitStep i) j=offset b x j := fun j hj => by
                  have := offset_other (b:=b) (x-unitStep i) hj; rw [sub_add_cancel] at this; exact this.symm
                have c' : ∀ j : Fin 4, (m+n < j.val → offset b (x-unitStep i) j=0) ∧ (j.val=m+n → offset b (x-unitStep i) j ≤ k) := fun j =>
                  ⟨fun l => by rw [o j (fun q => by rw [q] at l; exact lt_irrefl _ l)]; exact (c j).1 l,fun q => by rw [show j=i from Fin.ext q]; omega⟩
                have t := h2 (x-unitStep i) i (show m ≤ m+n by omega) ⟨e2,fun j l => (c' j).1 l⟩
                rw [sub_add_cancel] at t
                have a : slab b (m+n) (k+1) δ x=δ x := by unfold slab; rw [if_pos c]
                have a' : slab b (m+n) k δ (x+(-unitStep i))=δ (x-unitStep i) := by rw [← sub_eq_add_neg]; unfold slab; rw [if_pos c']
                rw [a,a',← sub_eq_add_neg]
                linarith [(slab_le (b:=b) (m:=m+n) (k:=k) d0 x).1]
            · have : slab b (m+n) (k+1) δ x=0 := by unfold slab; rw [if_neg c]
              rw [this]; exact add_nonneg (slab_le d0 _).1 (add_nonneg (slab_le d0 _).1 (g0 _))
          calc _ ≤ _ := ell_mono (fun x => (slab_le d0 x).1) p
            _ ≤ ell (slab b (m+n) k δ)+ell (fun x => slab b (m+n) k δ (x+(-unitStep i))+g (x+(-unitStep i))) := ell_add _ _
            _ ≤ ell (slab b (m+n) k δ)+(ell (slab b (m+n) k δ)+ell g) := by
              gcongr
              refine (ell_add _ _).trans (le_of_eq ?_)
              rw [ell_shift (slab b (m+n) k δ),ell_shift g]
            _ ≤ C*ell g+(C*ell g+ell g) := by gcongr
            _ = _ := by ring
        · refine (ell_mono (g:=slab b (m+n) k δ) (fun x => (slab_le d0 x).1) fun x => ?_).trans (h.trans (by nlinarith [ell_nonneg g]))
          have c : ∀ l : ℕ, ∀ j : Fin 4, (m+n < j.val → offset b x j=0) ∧ (j.val=m+n → offset b x j ≤ l) := fun l j =>
            ⟨fun e => by omega,fun e => by omega⟩
          unfold slab; rw [if_pos (c _),if_pos (c _)]
    intro n
    induction n with
    | zero => exact start 0 (Or.inl rfl)
    | succ n ih => exact start (n+1) (Or.inr (ih b))
  obtain ⟨C,C0,H⟩ := key 4 0
  refine ⟨C,C0,fun N hN δ g d0 g0 h1 h2 => ?_⟩
  have := H N hN δ g d0 g0 h1 h2
  have e : slab b (m+4) 0 δ=δ := by
    funext x; unfold slab
    rw [if_pos fun j => ⟨fun e => by omega,fun e => by omega⟩]
  rwa [e] at this

/-! ## The Poincaré inequality for sites -/
section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
open Classical in
/-- The sum of the transported values of `ψ` in the cell with base point `y`, divided by the number of its sites. The value is zero if
`y` is not a base point. -/
def cellMean (b : ℕ) (W : Lattice N × Fin 4 → (V ≃ₗᵢ[ℝ] V)) (ψ : Lattice N → V) (y : Lattice N) : V :=
  if ∀ i, offset b y i=0 then ((b:ℝ)^4)⁻¹ • ∑ d : Fin 4 → Fin b, frame b W (y+cellPoint d) (ψ (y+cellPoint d)) else 0
/-- The size of the covariant differences. -/
def slopes (W : Lattice N × Fin 4 → (V ≃ₗᵢ[ℝ] V)) (ψ : Lattice N → V) (x : Lattice N) : ℝ := ∑ i, ‖W (x,i) (ψ (x+unitStep i))-ψ x‖
lemma point_offset {b : ℕ} (hN : b ∣ N.val) (y : Lattice N) (h : ∀ i, offset b y i=0) (d : Fin 4 → Fin b) (i) : offset b (y+cellPoint d) i=d i := by
  haveI : NeZero N.val := ⟨N.pos.ne'⟩
  have h := h i
  unfold offset at h ⊢
  change (y i+((d i).val : ZMod N.val)).val%b=_
  rw [ZMod.val_add,ZMod.val_natCast,Nat.mod_mod_of_dvd _ hN,Nat.add_mod,h,Nat.mod_mod_of_dvd _ hN,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (d i).isLt]
lemma point_corner {b : ℕ} (hN : b ∣ N.val) (y : Lattice N) (h : ∀ i, offset b y i=0) (d : Fin 4 → Fin b) : corner b (y+cellPoint d) 0=y := by
  funext i
  change (if i.val<0 then _ else (y i+((d i).val : ZMod N.val))-(offset b (y+cellPoint d) i : ZMod N.val))=y i
  rw [if_neg (by omega),point_offset hN y h d i,add_sub_cancel_right]
open Classical in
/-- The size of the covariant differences along the links of the tree. -/
def treeSlopes (b : ℕ) (W : Lattice N × Fin 4 → (V ≃ₗᵢ[ℝ] V)) (ψ : Lattice N → V) (x : Lattice N) : ℝ :=
  ∑ i, if TreeLink b x i then ‖W (x,i) (ψ (x+unitStep i))-ψ x‖ else 0
/-- **A field with small covariant differences along the tree and small cell averages is small.** -/
theorem poincare_tree {b : ℕ} (hb : 0<b) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ+), b ∣ N.val → ∀ (W : Lattice N × Fin 4 → (V ≃ₗᵢ[ℝ] V)) (ψ : Lattice N → V),
    ell (fun x => ‖ψ x‖) ≤ C*(ell (treeSlopes b W ψ)+ell fun x => ‖cellMean b W ψ x‖) := by
  classical
  obtain ⟨C,C0,H⟩ := sweep hb 0
  have b0 : (0:ℝ)<b := by exact_mod_cast hb
  refine ⟨C+b^4*(1+C),by positivity,fun N hN W ψ => ?_⟩
  set δ : Lattice N → ℝ := fun x => ‖frame b W x (ψ x)-ψ (corner b x 0)‖ with hδ
  have s0 : ∀ x, 0 ≤ treeSlopes b W ψ x := fun x => Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have D : ell δ ≤ C*ell (treeSlopes b W ψ) := by
    refine H N hN δ _ (fun x => norm_nonneg _) s0 (fun x h => ?_) fun x i _ t => ?_
    · have h : ∀ j, offset b x j=0 := fun j => h j (Nat.zero_le _)
      have e : corner b x 0=x := by funext i; unfold corner; simp [h i]
      have : δ x=0 := by simp only [hδ]; rw [frame_base W x h,e]; simp
      rw [this]; exact s0 x
    · simp only [hδ]
      rw [frame_tree hb hN W x i t,corner_step hb hN x i t.1 0 (Nat.zero_le _)]
      have e : (frame b W x*W (x,i)) (ψ (x+unitStep i))-ψ (corner b x 0)=
          (frame b W x (ψ x)-ψ (corner b x 0))+frame b W x (W (x,i) (ψ (x+unitStep i))-ψ x) := by
        rw [map_sub]; change frame b W x (W (x,i) _)-_=_; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]; gcongr
      refine le_trans (le_of_eq (if_pos t).symm) (Finset.single_le_sum (f:=fun i => if TreeLink b x i then ‖W (x,i) (ψ (x+unitStep i))-ψ x‖ else 0)
        (fun _ _ => ?_) (Finset.mem_univ i))
      split_ifs <;> positivity
  set F : Lattice N → ℝ := fun y => if ∀ i, offset b y i=0 then ‖ψ y‖ else 0 with hF
  have F0 : ∀ y, 0 ≤ F y := fun y => by simp only [hF]; split_ifs <;> simp
  have card : (Finset.univ : Finset (Fin 4 → Fin b)).card=b^4 := by simp
  have E : ell F ≤ (ell fun x => ‖cellMean b W ψ x‖)+ell δ := by
    have p : ∀ y, F y ≤ ‖cellMean b W ψ y‖+((b:ℝ)^4)⁻¹*∑ d : Fin 4 → Fin b, δ (y+cellPoint d) := fun y => by
      by_cases h : ∀ i, offset b y i=0
      · have e : ψ y=cellMean b W ψ y-((b:ℝ)^4)⁻¹ • ∑ d : Fin 4 → Fin b, (frame b W (y+cellPoint d) (ψ (y+cellPoint d))-ψ y) := by
          unfold cellMean
          rw [if_pos h,Finset.sum_sub_distrib,smul_sub,sub_sub_cancel,Finset.sum_const,card,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
          push_cast; rw [inv_mul_cancel₀ (by positivity),one_smul]
        simp only [hF]; rw [if_pos h]
        conv_lhs => rw [e]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun d _ => ?_))
        simp only [hδ]; rw [point_corner hN y h d]
      · simp only [hF]; rw [if_neg h]; positivity
    refine (ell_mono F0 p).trans ((ell_add _ _).trans ?_)
    gcongr
    rw [ell_mul _ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (ell_sum _ _) (by positivity)).trans (le_of_eq ?_)
    simp only [ell_shift δ]
    rw [Finset.sum_const,card,nsmul_eq_mul]; push_cast; rw [← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  have P : ∀ x, ‖ψ x‖ ≤ δ x+∑ d : Fin 4 → Fin b, F (x+(-cellPoint d)) := fun x => by
    have a : F (corner b x 0)=‖ψ (corner b x 0)‖ := by simp only [hF]; rw [if_pos (base_offset hb hN x)]
    have c : x+(-cellPoint fun i => ⟨offset b x i,Nat.mod_lt _ hb⟩)=corner b x 0 := by
      rw [← sub_eq_add_neg,sub_eq_iff_eq_add]; exact base_add hb x
    have : F (corner b x 0) ≤ ∑ d : Fin 4 → Fin b, F (x+(-cellPoint d)) := by
      rw [← c]; exact Finset.single_le_sum (f:=fun d : Fin 4 → Fin b => F (x+(-cellPoint d))) (fun _ _ => F0 _) (Finset.mem_univ _)
    calc ‖ψ x‖=‖frame b W x (ψ x)‖ := (LinearIsometryEquiv.norm_map _ _).symm
      _ ≤ δ x+‖ψ (corner b x 0)‖ := by simp only [hδ]; exact norm_le_norm_sub_add _ _
      _ ≤ _ := by rw [← a]; gcongr
  have S := ell_nonneg (treeSlopes b W ψ)
  have M := ell_nonneg fun x => ‖cellMean b W ψ x‖
  calc _ ≤ _ := ell_mono (fun _ => norm_nonneg _) P
    _ ≤ ell δ+∑ d : Fin 4 → Fin b, ell F := (ell_add _ _).trans (by
      gcongr; refine (ell_sum _ _).trans (le_of_eq (Finset.sum_congr rfl fun d _ => ell_shift F _)))
    _ = ell δ+b^4*ell F := by rw [Finset.sum_const,card,nsmul_eq_mul]; push_cast; rfl
    _ ≤ C*ell (treeSlopes b W ψ)+b^4*((ell fun x => ‖cellMean b W ψ x‖)+C*ell (treeSlopes b W ψ)) := by gcongr; exact E.trans (by gcongr)
    _ ≤ _ := by
      have x1 : 0 ≤ C*ell fun x => ‖cellMean b W ψ x‖ := by positivity
      have x2 : 0 ≤ (b:ℝ)^4*(C*ell fun x => ‖cellMean b W ψ x‖) := by positivity
      have x3 : 0 ≤ (b:ℝ)^4*ell (treeSlopes b W ψ) := by positivity
      nlinarith
/-- **A field with small covariant differences and small cell averages is small.** -/
theorem poincare {b : ℕ} (hb : 0<b) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ+), b ∣ N.val → ∀ (W : Lattice N × Fin 4 → (V ≃ₗᵢ[ℝ] V)) (ψ : Lattice N → V),
    ell (fun x => ‖ψ x‖) ≤ C*(ell (slopes W ψ)+ell fun x => ‖cellMean b W ψ x‖) := by
  classical
  obtain ⟨C,C0,H⟩ := poincare_tree (V:=V) hb
  refine ⟨C,C0,fun N hN W ψ => (H N hN W ψ).trans ?_⟩
  gcongr
  refine ell_mono (fun x => Finset.sum_nonneg fun i _ => by split_ifs <;> positivity) fun x => Finset.sum_le_sum fun i _ => ?_
  split_ifs <;> simp
end
end
end Paper
