import HiddenLinks
import VacuumBounds

/-! # The Wilson plaquettes touching a hidden link

The common displacement of the odd fine sites preserves their separation.
A plaquette can therefore use at most one hidden link, and can use it
only once. The assertions include the smallest fine side, two.
-/

namespace Paper.Occupied
noncomputable section
variable {N : ℕ+}

/-- Only the two edges in direction zero can be hidden, in the Wilson
ordering of the axes. -/
def hiddenFaces (x : Lattice N) : Finset (Lattice (N*2) × Fin 4 × Fin 4) :=
  Finset.univ.filter fun e => e.2.1 = 0 ∧ 0 < e.2.2 ∧
    (e.1 = (hiddenLink x).1 ∨ e.1 + unitStep e.2.2 = (hiddenLink x).1)

@[simp] theorem mem_hiddenFaces {x : Lattice N} {y : Lattice (N*2)} {i j : Fin 4} :
    (y,i,j) ∈ hiddenFaces x ↔ i = 0 ∧ 0 < j ∧
      (y = (hiddenLink x).1 ∨ y + unitStep j = (hiddenLink x).1) := by
  simp [hiddenFaces]

theorem hiddenFaces_mem (x : Lattice N) :
    ((hiddenLink x).1,0,1) ∈ hiddenFaces x :=
  mem_hiddenFaces.mpr ⟨rfl, by decide, Or.inl rfl⟩

/-- The four positive-edge indices in the traversal order of the plaquette. -/
theorem mem_hiddenFaces_iff_edges (x : Lattice N) (y : Lattice (N*2)) (i j : Fin 4) :
    (y,i,j) ∈ hiddenFaces x ↔ i < j ∧
      ((y,i) = hiddenLink x ∨ (y + unitStep i,j) = hiddenLink x ∨
       (y + unitStep j,i) = hiddenLink x ∨ (y,j) = hiddenLink x) := by
  simp only [mem_hiddenFaces, hiddenLink, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,hj,hy | hy⟩
    · exact ⟨hj,Or.inl ⟨hy,rfl⟩⟩
    · exact ⟨hj,Or.inr (Or.inr (Or.inl ⟨hy,rfl⟩))⟩
  · rintro ⟨hij,h⟩
    have hj : (0 : Fin 4) < j := by omega
    rcases h with h | h | h | h
    · exact ⟨h.2,hj,Or.inl h.1⟩
    · exact (hj.ne' h.2).elim
    · exact ⟨h.2,hj,Or.inr h.1⟩
    · exact (hj.ne' h.2).elim

/-- No two displaced odd sites are nearest neighbors. -/
theorem hiddenFaces_no_step (x z : Lattice N) (j : Fin 4) :
    (hiddenLink x).1 + unitStep j ≠ (hiddenLink z).1 :=
  hiddenLink_shift_ne x z j

theorem hiddenFaces_not_both (x z : Lattice N) (y : Lattice (N*2)) (i j : Fin 4) :
    ¬ ((y,i) = hiddenLink x ∧ (y + unitStep j,i) = hiddenLink z) := by
  rintro ⟨h₁,h₃⟩
  apply hiddenFaces_no_step x z j
  rw [← h₁, ← h₃]

private theorem hiddenFaces_origin_injective {x z : Lattice N}
    (h : (hiddenLink x).1 = (hiddenLink z).1) : x = z := by
  apply hiddenLink_injective (N:=N)
  exact Prod.ext h rfl

theorem hiddenFaces_unique {x z : Lattice N} {e : Lattice (N*2) × Fin 4 × Fin 4}
    (hx : e ∈ hiddenFaces x) (hz : e ∈ hiddenFaces z) : x = z := by
  obtain ⟨y,i,j⟩ := e
  rcases (mem_hiddenFaces.mp hx).2.2 with a | a <;>
    rcases (mem_hiddenFaces.mp hz).2.2 with b | b
  · exact hiddenFaces_origin_injective (a.symm.trans b)
  · exact (hiddenFaces_no_step x z j (by rw [← a,b])).elim
  · exact (hiddenFaces_no_step z x j (by rw [← b,a])).elim
  · exact hiddenFaces_origin_injective (a.symm.trans b)

theorem hiddenFaces_disjoint {x z : Lattice N} (hne : x ≠ z) :
    Disjoint (hiddenFaces x) (hiddenFaces z) :=
  Finset.disjoint_left.mpr fun _ hx hz => hne (hiddenFaces_unique hx hz)

private def hiddenFaceEntry (x : Lattice N) (p : Fin 3 × Bool) :
    Lattice (N*2) × Fin 4 × Fin 4 :=
  (if p.2 then (hiddenLink x).1 else (hiddenLink x).1 - unitStep p.1.succ, 0, p.1.succ)

private theorem hiddenFaceEntry_injective (x : Lattice N) :
    Function.Injective (hiddenFaceEntry x) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  have h : a.succ = c.succ := congrArg (fun p : Lattice (N*2) × Fin 4 × Fin 4 => p.2.2) e
  have h' : a = c := Fin.succ_injective 3 h
  subst c
  have he := congrArg Prod.fst e
  have hn : (hiddenLink x).1 - unitStep a.succ ≠ (hiddenLink x).1 := by
    intro k
    apply hiddenFaces_no_step x x a.succ
    exact (congrArg (fun w : Lattice (N*2) => w + unitStep a.succ) k).symm.trans
      (sub_add_cancel _ _)
  cases b <;> cases d
  · rfl
  · exact (hn he).elim
  · exact (hn he.symm).elim
  · rfl

theorem hiddenFaces_card_eq (x : Lattice N) : (hiddenFaces x).card = 6 := by
  have he : hiddenFaces x = Finset.univ.image (hiddenFaceEntry x) := by
    apply Finset.Subset.antisymm
    · rintro ⟨y,i,j⟩ hface
      rw [Finset.mem_image]
      obtain ⟨rfl,hj,hy⟩ := mem_hiddenFaces.mp hface
      obtain ⟨a,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj.ne'
      rcases hy with h | h
      · exact ⟨(a,true),Finset.mem_univ _,by simp [hiddenFaceEntry,h]⟩
      · have hh : y = (hiddenLink x).1 - unitStep a.succ := by rw [← h,add_sub_cancel_right]
        exact ⟨(a,false),Finset.mem_univ _,by simp [hiddenFaceEntry,hh]⟩
    · intro e he
      obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_image.mp he
      cases b <;> simp [hiddenFaceEntry]
  rw [he,Finset.card_image_of_injective _ (hiddenFaceEntry_injective x),Finset.card_univ]
  simp

theorem hiddenFaces_card (x : Lattice N) : (hiddenFaces x).card ≤ 6 :=
  (hiddenFaces_card_eq x).le

/-- A change on just the selected edge leaves every other ordered plaquette intact. -/
theorem hiddenFaces_plaquette_congr {x : Lattice N} {y : Lattice (N*2)} {i j : Fin 4}
    {U V : GaugeField (N*2)} (hij : i < j) (h : (y,i,j) ∉ hiddenFaces x)
    (ha : ∀ e, e ≠ hiddenLink x → U e = V e) :
    plaquette U y i j = plaquette V y i j := by
  have he := mt (mem_hiddenFaces_iff_edges x y i j).mpr h
  rw [plaquette,plaquette,ha (y,i) (fun h₁ => he ⟨hij,Or.inl h₁⟩),
    ha (y + unitStep i,j) (fun h₂ => he ⟨hij,Or.inr (Or.inl h₂)⟩),
    ha (y + unitStep j,i) (fun h₃ => he ⟨hij,Or.inr (Or.inr (Or.inl h₃))⟩),
    ha (y,j) (fun h₄ => he ⟨hij,Or.inr (Or.inr (Or.inr h₄))⟩)]

end
end Paper.Occupied
