import XuGap.ActualFiniteSU2OverlapU01
import XuGap.AdjointShift

/-!
# The same four axes, forward steps and spin seams

The matrix sites use the tuple order of the original regulator.
-/

noncomputable section
namespace XuGap

open ActualFiniteSU2OverlapU01

variable {n : ℕ} [NeZero n]

def tupleSite (n : ℕ) [NeZero n] : Site n ≃ BoxSite n where
  toFun x i := ZMod.finEquiv n (coord x i)
  invFun x := ((ZMod.finEquiv n).symm (x 0),(ZMod.finEquiv n).symm (x 1),
    (ZMod.finEquiv n).symm (x 2),(ZMod.finEquiv n).symm (x 3))
  left_inv x := by simp [coord]
  right_inv x := by
    funext i
    fin_cases i <;> simp [coord]

theorem tupleSite_apply (x : Site n) (i : Fin 4) :
    tupleSite n x i = ZMod.finEquiv n (coord x i) := rfl

theorem tupleSite_step (x : Site n) (i : Fin 4) :
    tupleSite n (advance x i) = nextSite (tupleSite n x) i := by
  funext j
  rw [nextSite,Pi.add_apply,Pi.single_apply,tupleSite_apply,tupleSite_apply]
  fin_cases i <;> fin_cases j <;> simp [coord,advance]

theorem finStep_cut (t : Fin n) : ZMod.finEquiv n t + 1 = 0 ↔ t.val + 1 = n := by
  rw [← map_one (ZMod.finEquiv n),← map_add,map_eq_zero_iff _ (ZMod.finEquiv n).injective]
  cases n with
  | zero => exact Fin.elim0 t
  | succ k =>
    rw [Fin.ext_iff, Fin.val_add_one,Fin.val_zero]
    by_cases h : t = Fin.last k
    · simp [h]
    rw [if_neg h]
    have he : t.val ≠ k := fun hk => h (Fin.ext hk)
    omega

theorem tupleSite_seam (x : Site n) (i : Fin 4) :
    ActualFiniteSU2OverlapU01.spinSeam x i = XuGap.spinSeam (tupleSite n x) i := by
  simp only [ActualFiniteSU2OverlapU01.spinSeam,XuGap.spinSeam,tupleSite_apply,finStep_cut]

def tupleLink (n : ℕ) [NeZero n] : Link n ≃ BoxEdge n :=
  Equiv.prodCongr (tupleSite n) (Equiv.refl _)

theorem tupleLink_apply (x : Site n) (i : Fin 4) :
    tupleLink n (x,i) = (tupleSite n x,i) := rfl

end XuGap

#print axioms XuGap.tupleSite_apply
#print axioms XuGap.tupleSite_step
#print axioms XuGap.finStep_cut
#print axioms XuGap.tupleSite_seam
#print axioms XuGap.tupleLink_apply
