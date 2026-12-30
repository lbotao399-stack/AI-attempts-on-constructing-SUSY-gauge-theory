import TreeCellsPort
import ActualHardTwoHaar

/-! The original increasing-direction cell tree, shifted so its roots are
the literal odd sites of Paper.fermionLinks. All periods, including N=1. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Classical Matrix Complex MeasureTheory
open scoped BigOperators

variable (N : ℕ+)

def rootRelative (x : Paper.Lattice (N*2)) : Paper.Lattice (N*2) := x - (fun _=>1)

def rootTree (e : FineLink N) : Prop :=
  Paper.TreeLink 2 (rootRelative N e.1) e.2

theorem relative_root_val (x : Paper.Lattice N) (j : Fin 4) :
    (rootRelative N (Paper.fineSite x) j).val=2*(x j).val := by
  change (((2*(x j).val+1:ℕ):ZMod (N*2:ℕ+).val)-1).val=_
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  apply ZMod.val_natCast_of_lt
  have h := ZMod.val_lt (x j)
  change 2*(x j).val<N.val*2
  omega

theorem relative_root_offset (x : Paper.Lattice N) (j : Fin 4) :
    Paper.offset 2 (rootRelative N (Paper.fineSite x)) j=0 := by
  change (rootRelative N (Paper.fineSite x) j).val%2=0
  rw [relative_root_val N x j]
  omega

theorem relative_step (x : Paper.Lattice (N*2)) (j : Fin 4) :
    rootRelative N (x+Paper.unitStep j)=rootRelative N x+Paper.unitStep j := by
  unfold rootRelative
  abel

theorem first_rootTree (e : CoarseLink N) : rootTree N (firstLink N e) := by
  unfold rootTree firstLink Paper.TreeLink
  simp [relative_root_offset]

theorem tree_ne_second (e : FineLink N) (h : rootTree N e) (q : CoarseLink N) :
    e ≠ secondLink N q := by
  intro ee
  subst e
  have he : Paper.offset 2 (rootRelative N (secondLink N q).1) q.2=1 := by
    unfold secondLink
    rw [relative_step,Paper.offset_step (by decide) (by exact dvd_mul_left 2 N.val),
      relative_root_offset]
  exact (by omega : ¬(1+1<2)) (he ▸ h.1)

abbrev TreeIndex := {e : RIndex N // rootTree N e.val}
abbrev FreeIndex := {e : RIndex N // ¬rootTree N e.val}


abbrev TreeField := TreeIndex N → Paper.SU2
abbrev FreeField := FreeIndex N → Paper.SU2

def treeIndex (e : FineLink N) (h : rootTree N e) : TreeIndex N :=
  ⟨⟨e, by rintro ⟨q,hq⟩; exact tree_ne_second N e h q hq.symm⟩,h⟩

/-- Translated original even-root tree path field; only the fifteen actual
tree links in each cell can contribute. Other read coordinates set to 1. -/
def shiftedTree (T : TreeField N) (e : FineLink N) : Paper.SU2 :=
  let e' : FineLink N := (e.1+(fun _=>1),e.2)
  if h : rootTree N e' then T (treeIndex N e' h) else 1

def treeFrame (T : TreeField N) (x : Paper.Lattice (N*2)) : Paper.SU2 :=
  Paper.frame 2 (shiftedTree N T) (rootRelative N x)

theorem treeFrame_root (T : TreeField N) (x : Paper.Lattice N) :
    treeFrame N T (Paper.fineSite x)=1 := by
  exact Paper.frame_base _ _ (relative_root_offset N x)

theorem shiftedTree_at (T : TreeField N) (e : FineLink N) (h : rootTree N e) :
    shiftedTree N T (rootRelative N e.1,e.2)=T (treeIndex N e h) := by
  unfold shiftedTree
  have he : (rootRelative N e.1+(fun _=>1),e.2)=e := by
    rcases e with ⟨x,i⟩
    change (x-(fun _=>1)+(fun _=>1),i)=(x,i)
    rw [sub_add_cancel]
  simp only [he,dif_pos h]

theorem treeFrame_step (T : TreeField N) (e : FineLink N) (h : rootTree N e) :
    treeFrame N T (e.1+Paper.unitStep e.2)=treeFrame N T e.1*T (treeIndex N e h) := by
  unfold treeFrame
  rw [relative_step,Paper.frame_tree (by decide) (by exact dvd_mul_left 2 N.val) _ _ _ h,
      shiftedTree_at N T e h]

theorem treeFrame_measurable (x : Paper.Lattice (N*2)) :
    Measurable (fun T : TreeField N => treeFrame N T x) := by
  have hs : ∀ e, Measurable (fun T : TreeField N => shiftedTree N T e) := by
    intro e
    let e' : FineLink N := (e.1+(fun _=>1),e.2)
    change Measurable (fun T : TreeField N => if h : rootTree N e' then T (treeIndex N e' h) else 1)
    by_cases h : rootTree N e'
    · simp only [dif_pos h]
      exact measurable_pi_apply _
    · simp only [dif_neg h]
      exact measurable_const
  have hl (s : Paper.Lattice (N*2)) (i : Fin 4) (k : ℕ) :
      Measurable (fun T : TreeField N => Paper.line (shiftedTree N T) s i k) := by
    induction k with
    | zero=>exact measurable_const
    | succ k ih=>exact ih.mul (hs _)
  unfold treeFrame Paper.frame
  exact (((hl _ _ _).mul (hl _ _ _)).mul (hl _ _ _)).mul (hl _ _ _)

end
end Step17Source.Occupied.HardTwo
