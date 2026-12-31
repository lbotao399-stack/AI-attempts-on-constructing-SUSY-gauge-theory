import Paper.Target

/-! Copy of `n1/research/overlap_actual_source_20261231/auxiliary-boundary/FineBoundaryTopology.lean` by Renko6626 (commit `fd26954ee`);
only the module names and the namespace (`Step18Aux.Boundary` there) are changed. -/

/-! Actual doubled-lattice site reflection geometry. The two boundary slices
are fine time 0 and N. Only tangential fine links on those slices are shared.
Every other fine link is assigned to exactly one slab. Every elementary
fine plaquette lies completely in one slab together with its boundary, or
entirely on the shared boundary. No coarse plaquette replacement. -/
set_option autoImplicit false
noncomputable section
namespace AuxBoundary
open Paper

inductive Slab
  | boundary | plus | minus
  deriving DecidableEq, Repr

abbrev FineSite (N : ℕ+) := Paper.Lattice (N*2)
abbrev FineLink (N : ℕ+) := FineSite N × Fin 4
abbrev FinePlaquette (N : ℕ+) := FineSite N × Fin 4 × Fin 4

def normalTag (N : ℕ+) (t : ℕ) : Slab :=
  if t<N.val then .plus else .minus

def tangentTag (N : ℕ+) (t : ℕ) : Slab :=
  if t=0 ∨ t=N.val then .boundary else normalTag N t

def linkTag {N : ℕ+} (axis : Fin 4) (e : FineLink N) : Slab :=
  if e.2=axis then normalTag N (e.1 axis).val else tangentTag N (e.1 axis).val

def faceTag {N : ℕ+} (axis : Fin 4) (p : FinePlaquette N) : Slab :=
  if p.2.1=axis ∨ p.2.2=axis then normalTag N (p.1 axis).val else tangentTag N (p.1 axis).val

/-- Literal boundary plus the indicated slab (boundary itself is counted
only once). -/
def Allowed (s e : Slab) : Prop := e=.boundary ∨ e=s

instance (s e : Slab) : Decidable (Allowed s e) := inferInstanceAs (Decidable (e=.boundary ∨ e=s))

theorem allowed_same (s : Slab) : Allowed s s := Or.inr rfl

theorem allowed_normal_tangent (N : ℕ+) (t : ℕ) :
    Allowed (normalTag N t) (tangentTag N t) := by
  unfold tangentTag
  split <;> simp [Allowed, *]

theorem val_shift_axis {N : ℕ+} (x : FineSite N) (axis i : Fin 4) (h : i≠axis) :
    ((x+unitStep (N:=N*2) i) axis).val=(x axis).val := by
  change (x axis + (unitStep (N:=N*2) i) axis).val=_
  rw [unitStep,Pi.single_eq_of_ne (Ne.symm h),add_zero]

/-- The adjacent fine vertex in the normal direction; includes torus wrap. -/
theorem val_shift_normal {N : ℕ+} (x : FineSite N) (axis : Fin 4) :
    ((x+unitStep (N:=N*2) axis) axis).val=((x axis).val+1)%(N.val*2) := by
  change ((x axis)+(unitStep (N:=N*2) axis) axis).val=_
  rw [unitStep,Pi.single_eq_same,ZMod.val_add]
  have hn : (N*2 : ℕ+).val≠1 := by
    have := N.pos
    change N.val*2≠1
    omega
  rw [ZMod.val_one'' hn]
  rfl

theorem val_hop_axis {N : ℕ+} (x : FineSite N) (axis i : Fin 4) (h : i≠axis) :
    (x axis+(unitStep (N:=N*2) i) axis).val=(x axis).val :=
  val_shift_axis x axis i h

theorem val_hop_normal {N : ℕ+} (x : FineSite N) (axis : Fin 4) :
    (x axis+(unitStep (N:=N*2) axis) axis).val=((x axis).val+1)%(N.val*2) :=
  val_shift_normal x axis

/-- A normal fine link never jumps between strict slabs: its two tangent
endpoint links are either in its own slab or on a shared boundary plane. -/
theorem successor_tangent (N : ℕ+) (t : ℕ) (ht : t<N.val*2) :
    Allowed (normalTag N t) (tangentTag N ((t+1)%(N.val*2))) := by
  have hN := N.pos
  by_cases h : t+1<N.val*2
  · rw [Nat.mod_eq_of_lt h]
    unfold tangentTag normalTag Allowed
    split_ifs <;> simp_all <;> omega
  · have he : t+1=N.val*2 := by omega
    rw [he,Nat.mod_self]
    simp [Allowed,tangentTag]

/-- Exact four positive-root links of Paper.plaquette, no redefined
geometry. Opposite directions use inverses of these links. -/
def faceLinks {N : ℕ+} (p : FinePlaquette N) : List (FineLink N) :=
  [(p.1,p.2.1),(p.1+unitStep (N:=N*2) p.2.1,p.2.2),(p.1,p.2.2),(p.1+unitStep (N:=N*2) p.2.2,p.2.1)]

theorem linkTag_normal {N : ℕ+} (axis : Fin 4) (x : FineSite N) :
    linkTag axis (x,axis)=normalTag N (x axis).val := by simp [linkTag]

theorem linkTag_tangent {N : ℕ+} (axis i : Fin 4) (x : FineSite N) (hi : i≠axis) :
    linkTag axis (x,i)=tangentTag N (x axis).val := by simp [linkTag,hi]

theorem linkTag_normShift {N : ℕ+} (axis i : Fin 4) (x : FineSite N) (hi : i≠axis) :
    linkTag axis (x+unitStep (N:=N*2) axis,i)=
      tangentTag N (((x axis).val+1)%(N.val*2)) := by
  rw [linkTag_tangent axis i _ hi,val_shift_normal (N:=N) x axis]

theorem linkTag_tanShift {N : ℕ+} (axis i j : Fin 4) (x : FineSite N) (hi : i≠axis) :
    linkTag axis (x+unitStep (N:=N*2) i,j)=linkTag axis (x,j) := by
  unfold linkTag
  dsimp only
  rw [val_shift_axis (N:=N) x axis i hi]

theorem faceLinks_allowed {N : ℕ+} (axis : Fin 4) (p : FinePlaquette N)
    (hp : p.2.1≠p.2.2) : ∀ e∈faceLinks p, Allowed (faceTag axis p) (linkTag axis e) := by
  rcases p with ⟨x,i,j⟩
  dsimp at hp
  have ht : (x axis).val<N.val*2 := ZMod.val_lt _
  have hn := successor_tangent N (x axis).val ht
  have hnt := allowed_normal_tangent N (x axis).val
  by_cases hi : i=axis
  · subst i
    have hj : j≠axis := Ne.symm hp
    have hf : faceTag axis (N:=N) (x,axis,j)=normalTag N (x axis).val := by simp [faceTag]
    rw [hf]
    intro e he
    simp only [faceLinks,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · rw [linkTag_normal (N:=N)]; exact allowed_same _
    · rw [linkTag_normShift (N:=N) axis j x hj]; exact hn
    · rw [linkTag_tangent (N:=N) axis j x hj]; exact hnt
    · rw [linkTag_tanShift (N:=N) axis j axis x hj,linkTag_normal (N:=N)]; exact allowed_same _
  · by_cases hj : j=axis
    · subst j
      have hf : faceTag axis (N:=N) (x,i,axis)=normalTag N (x axis).val := by simp [faceTag]
      rw [hf]
      intro e he
      simp only [faceLinks,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl
      · rw [linkTag_tangent (N:=N) axis i x hi]; exact hnt
      · rw [linkTag_tanShift (N:=N) axis i axis x hi,linkTag_normal (N:=N)]; exact allowed_same _
      · rw [linkTag_normal (N:=N)]; exact allowed_same _
      · rw [linkTag_normShift (N:=N) axis i x hi]; exact hn
    · have hf : faceTag axis (N:=N) (x,i,j)=tangentTag N (x axis).val := by simp [faceTag,hi,hj]
      rw [hf]
      intro e he
      simp only [faceLinks,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl
      · rw [linkTag_tangent (N:=N) axis i x hi]; exact allowed_same _
      · rw [linkTag_tanShift (N:=N) axis i j x hi,linkTag_tangent (N:=N) axis j x hj]; exact allowed_same _
      · rw [linkTag_tangent (N:=N) axis j x hj]; exact allowed_same _
      · rw [linkTag_tanShift (N:=N) axis j i x hj,linkTag_tangent (N:=N) axis i x hi]; exact allowed_same _

/-- If two actual gauge fields agree on one closed slab, every literal
elementary plaquette of that slab has the same value. -/
theorem plaquette_agree {N : ℕ+} (axis : Fin 4) (s : Slab)
    (U V : GaugeField (N*2))
    (h : ∀ e,Allowed s (linkTag axis e) → U e=V e)
    (p : FinePlaquette N) (hp : p.2.1≠p.2.2) (hs : faceTag axis p=s) :
    plaquette U p.1 p.2.1 p.2.2=plaquette V p.1 p.2.1 p.2.2 := by
  have he : ∀ e∈faceLinks p,U e=V e := fun e hm => h e (hs ▸ faceLinks_allowed axis p hp e hm)
  unfold plaquette
  rw [he _ (by simp [faceLinks]),he _ (by simp [faceLinks]),
    he _ (by simp [faceLinks]),he _ (by simp [faceLinks])]

#print axioms successor_tangent
#print axioms val_shift_normal
#print axioms faceLinks_allowed
#print axioms plaquette_agree
end AuxBoundary
