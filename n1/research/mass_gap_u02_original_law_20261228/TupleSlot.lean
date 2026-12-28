import XuGap.TupleSpin
import XuGap.TupleColor
import XuGap.TupleConfig
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Two descriptions of the full Majorana slot

The reversal of the colour triple occurs four times per site. It is
even on the full space, independently of the parity of the volume.
-/

noncomputable section
open Matrix Equiv
namespace XuGap
open ActualFiniteSU2OverlapU01

def reverseColor (n : ℕ) : Perm (FullSlot n) :=
  Equiv.prodCongrRight fun _ : ChiralPair =>
    Equiv.prodCongrRight fun _ : BoxSite n => colorFlip

theorem reverseColor_sign (n : ℕ) [NeZero n] : Perm.sign (reverseColor n) = 1 := by
  rw [reverseColor, Perm.sign_prodCongrRight, Fintype.prod_prod_type]
  simp [Fin.prod_univ_two, Int.units_mul_self]

theorem colorFlip_twice (a : Fin 3) : colorFlip (colorFlip a) = a :=
  Equiv.swap_apply_self _ _ _

def rawTupleSlot (n : ℕ) [NeZero n] : FullSlot n ≃ Slot n where
  toFun a := ((tupleSite n).symm a.2.1,spinNumber a.1,a.2.2)
  invFun b := (spinNumber.symm b.2.1,tupleSite n b.1,b.2.2)
  left_inv a := by simp
  right_inv b := by simp

def tupleSlot (n : ℕ) [NeZero n] : FullSlot n ≃ Slot n :=
  (reverseColor n).trans (rawTupleSlot n)

variable {n : ℕ} [NeZero n]

theorem tupleSlot_apply (s : ChiralPair) (x : BoxSite n) (a : Fin 3) :
    tupleSlot n (s,x,a) = ((tupleSite n).symm x,spinNumber s,colorFlip a) := rfl

def tupleOp (n : ℕ) [NeZero n] : CBlock (FullSlot n) ≃ₐ[ℂ] Op n :=
  Matrix.reindexAlgEquiv ℂ ℂ (tupleSlot n)

theorem tupleOp_apply (A : CBlock (FullSlot n)) (i j : FullSlot n) :
    tupleOp n A (tupleSlot n i) (tupleSlot n j) = A i j := by
  change A ((tupleSlot n).symm _) ((tupleSlot n).symm _) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem tupleOp_star (A : CBlock (FullSlot n)) :
    tupleOp n (star A) = star (tupleOp n A) := rfl

end XuGap

#print axioms XuGap.reverseColor_sign
#print axioms XuGap.colorFlip_twice
#print axioms XuGap.tupleSlot_apply
#print axioms XuGap.tupleOp_apply
#print axioms XuGap.tupleOp_star
