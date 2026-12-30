import ActualRelativeCells

/-! Exact odd-root cell steps in the literal periodic lattice. The
positive crossing step uses the literal adjacent coarse root, even
at wraps. These are not coordinates for a new coarse gauge field. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Classical Matrix Complex MeasureTheory
open scoped BigOperators
variable (N : ℕ+)

def clearDigit (d : Bits) (i : Fin 4) : Bits := Function.update d i 0
def setDigit (d : Bits) (i : Fin 4) : Bits := Function.update d i 1
def cellBits (d : Bits) : Paper.Lattice (N*2) := fun j=>((d j).val:ZMod (N*2:ℕ+).val)

theorem decode_eq_root (x : Paper.Lattice N) (d : Bits) :
    cellDecode N (x,d)=Paper.fineSite x+cellBits N d := by
  funext j
  change ((2*(x j).val+(d j).val+1:ℕ):ZMod (N*2:ℕ+).val)=
    ((2*(x j).val+1:ℕ):ZMod (N*2:ℕ+).val)+((d j).val:ZMod (N*2:ℕ+).val)
  simp only [Nat.cast_add]
  abel

theorem cellBits_internal (d : Bits) (i : Fin 4) (hi : d i=0) :
    cellBits N d+Paper.unitStep i=cellBits N (setDigit d i) := by
  funext j
  change ((d j).val:ZMod (N*2:ℕ+).val)+Paper.unitStep i j=
    (((setDigit d i) j).val:ZMod (N*2:ℕ+).val)
  by_cases h:j=i
  · subst j
    simp [hi,setDigit,Paper.unitStep]
    change ((0:ℕ):ZMod (N*2:ℕ+).val)+1=((1:ℕ):ZMod (N*2:ℕ+).val)
    rw [Nat.cast_zero,Nat.cast_one,zero_add]
  · simp [h,setDigit,Paper.unitStep]
    exact add_zero _

theorem cellBits_crossing (d : Bits) (i : Fin 4) (hi : d i=1) :
    cellBits N d+Paper.unitStep i=Paper.unitStep i+Paper.unitStep i+cellBits N (clearDigit d i) := by
  funext j
  change ((d j).val:ZMod (N*2:ℕ+).val)+Paper.unitStep i j=
    Paper.unitStep i j+Paper.unitStep i j+(((clearDigit d i) j).val:ZMod (N*2:ℕ+).val)
  by_cases h:j=i
  · subst j
    simp [hi,clearDigit,Paper.unitStep]
    change ((1:ℕ):ZMod (N*2:ℕ+).val)+1=1+1+((0:ℕ):ZMod (N*2:ℕ+).val)
    rw [Nat.cast_one,Nat.cast_zero,add_zero]
  · simp [h,clearDigit,Paper.unitStep]
    change ((d j).val:ZMod (N*2:ℕ+).val)+0=0+0+((d j).val:ZMod (N*2:ℕ+).val)
    rw [add_zero,zero_add,zero_add]

theorem decode_internal_step (x : Paper.Lattice N) (d : Bits) (i : Fin 4)
    (hi : d i=0) :
    cellDecode N (x,d)+Paper.unitStep i=cellDecode N (x,setDigit d i) := by
  rw [decode_eq_root,decode_eq_root,add_assoc,cellBits_internal N d i hi]

theorem decode_crossing_step (x : Paper.Lattice N) (d : Bits) (i : Fin 4)
    (hi : d i=1) :
    cellDecode N (x,d)+Paper.unitStep i=cellDecode N (x+Paper.unitStep i,clearDigit d i) := by
  rw [decode_eq_root,decode_eq_root,add_assoc,cellBits_crossing N d i hi,Paper.site_twice]
  abel

theorem decode_offset (x : Paper.Lattice N) (d : Bits) (j : Fin 4) :
    Paper.offset 2 (rootRelative N (cellDecode N (x,d))) j=(d j).val := by
  change (rootRelative N (cellDecode N (x,d)) j).val%2=(d j).val
  rw [relative_decode_val]
  change (2*(x j).val+(d j).val)%2=(d j).val
  have h := (d j).isLt
  omega

theorem decode_tree_iff (x : Paper.Lattice N) (d : Bits) (i : Fin 4) :
    rootTree N (cellDecode N (x,d),i) ↔ d i=0 ∧ ∀ j, i<j→d j=0 := by
  unfold rootTree Paper.TreeLink
  simp only [decode_offset]
  constructor
  · intro h
    refine ⟨Fin.ext (by omega),?_⟩
    intro j hj
    exact Fin.ext (h.2 j hj)
  · rintro ⟨h,hj⟩
    refine ⟨?_,?_⟩
    · rw [h]; decide
    · intro j h'
      rw [hj j h']; rfl

theorem digit_reinsert (d : Bits) (i : Fin 4) (hi : d i=1) :
    setDigit (clearDigit d i) i=d := by
  funext j
  by_cases h:j=i
  · subst j; simp [setDigit,hi]
  · simp [setDigit,clearDigit,h]

theorem digit_ne_one_zero (d : Bits) (i : Fin 4) (h : d i≠1) : d i=0 := by
  have hi := (d i).isLt
  by_contra! hz
  apply h
  apply Fin.ext
  have hv : (d i).val≠0 := by intro e; exact hz (Fin.ext e)
  omega

def onlyDigit (i : Fin 4) : Bits := setDigit (fun _=>0) i

theorem decode_zero (x : Paper.Lattice N) :
    cellDecode N (x,fun _=>0)=Paper.fineSite x := by
  rw [decode_eq_root]
  have h : cellBits N (fun _=>0)=0 := by
    funext j
    change ((0:ℕ):ZMod (N*2:ℕ+).val)=0
    exact Nat.cast_zero
  rw [h,add_zero]

theorem decode_only (x : Paper.Lattice N) (i : Fin 4) :
    cellDecode N (x,onlyDigit i)=Paper.fineSite x+Paper.unitStep i := by
  rw [←decode_zero N x,decode_internal_step N x (fun _=>0) i rfl]
  rfl

end
end Step17Source.Occupied.HardTwo
