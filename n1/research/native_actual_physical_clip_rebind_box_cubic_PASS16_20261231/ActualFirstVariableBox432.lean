import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
abbrev ActualFirstVariableOffsetChoice (L m:ℕ):=Fin m→Fin 4→Fin L
abbrev ActualFirstVariablePathChoice (L m:ℕ):=
  ActualFirstVariableOffsetChoice L m×Equiv.Perm (Fin 4)

def actualFirstVariableOffset (L m:ℕ)
    (d:ActualFirstVariableOffsetChoice L m):Fin 4→ℤ:=
  fun i=>∑j:Fin m, (((d j i).val:ℤ)-(((L-1)/2:ℕ):ℤ))

def actualFirstVariableColumnScalar (L m:ℕ):ℂ:=
  ((((L:ℝ)*Real.sqrt L:ℝ):ℂ))/((L:ℂ)^(4*m)*24)

def actualFirstVariableResidue (L m:ℕ)(d:ActualFirstVariableOffsetChoice L m)
    (i:Fin 4):ZMod L:=
  (actualFirstVariableOffset L m d i:ZMod L)

theorem actualFirstVariableResidue_succ (L m:ℕ)
    (d:ActualFirstVariableOffsetChoice L (m+1))(i:Fin 4):
    actualFirstVariableResidue L (m+1) d i =
      ((d 0 i).val:ZMod L)-(((L-1)/2:ℕ):ZMod L)+
      actualFirstVariableResidue L m (fun j=>d j.succ) i:=by
  have h : actualFirstVariableOffset L (m+1) d i =
      ((d 0 i).val:ℤ) - (((L-1)/2:ℕ):ℤ) +
      actualFirstVariableOffset L m (fun j=>d j.succ) i := by
    simp only [actualFirstVariableOffset,Fin.sum_univ_succ]
  unfold actualFirstVariableResidue
  rw [h]
  simp only [Int.cast_add,Int.cast_sub,Int.cast_natCast]

variable (L m:ℕ) [NeZero L]

def actualFirstVariableHead (target:Fin 4→ZMod L)
    (tail:ActualFirstVariableOffsetChoice L m):Fin 4→Fin L:=
  fun i=>⟨(target i+(((L-1)/2:ℕ):ZMod L)-
    actualFirstVariableResidue L m tail i).val,ZMod.val_lt _⟩

def actualFirstVariableComplete (target:Fin 4→ZMod L)
    (tail:ActualFirstVariableOffsetChoice L m):
    ActualFirstVariableOffsetChoice L (m+1):=
  Fin.cases (actualFirstVariableHead L m target tail) tail

theorem actualFirstVariableComplete_residue (target:Fin 4→ZMod L)
    (tail:ActualFirstVariableOffsetChoice L m)(i:Fin 4):
    actualFirstVariableResidue L (m+1)
       (actualFirstVariableComplete L m target tail) i=target i:=by
  rw [actualFirstVariableResidue_succ]
  simp only [actualFirstVariableComplete,Fin.cases_zero,Fin.cases_succ,
    actualFirstVariableHead,ZMod.natCast_zmod_val]
  abel

def actualFirstVariableResidueFiber (target:Fin 4→ZMod L):Type:=
  {d:ActualFirstVariableOffsetChoice L (m+1) //
    ∀ i, actualFirstVariableResidue L (m+1) d i=target i}
noncomputable instance (target:Fin 4→ZMod L):
    Fintype (actualFirstVariableResidueFiber L m target):=by
  classical
  unfold actualFirstVariableResidueFiber
  exact Fintype.ofFinite _

/-- Exact number of legal offset tuples at one specified coarse
residue. The last m boxes are arbitrary, the first box unique.
No independent random path choice. -/
def actualFirstVariableResidueEquiv (target:Fin 4→ZMod L):
    actualFirstVariableResidueFiber L m target≃ActualFirstVariableOffsetChoice L m where
  toFun d j:=d.val j.succ
  invFun tail:=⟨actualFirstVariableComplete L m target tail,
    actualFirstVariableComplete_residue L m target tail⟩
  left_inv d:=by
    apply Subtype.ext
    funext j i
    refine Fin.cases ?_ (fun k=>?_ ) j
    · have hz:=d.property i
      rw [actualFirstVariableResidue_succ] at hz
      have hx:target i+(((L-1)/2:ℕ):ZMod L)-
          actualFirstVariableResidue L m (fun k=>d.val k.succ) i=
          ((d.val 0 i).val:ZMod L):=by
        rw [←hz]
        abel
      apply Fin.ext
      simp only [actualFirstVariableComplete,Fin.cases_zero,
        actualFirstVariableHead]
      rw [hx,ZMod.val_natCast,Nat.mod_eq_of_lt (d.val 0 i).isLt]
    · rfl
  right_inv tail:=by rfl

theorem actualFirstVariableResidueCard (target:Fin 4→ZMod L):
    Fintype.card (actualFirstVariableResidueFiber L m target)=L^(4*m):=by
  rw [Fintype.card_congr (actualFirstVariableResidueEquiv L m target)]
  simp [ActualFirstVariableOffsetChoice,Fintype.card_fun,pow_mul]

end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualFirstVariableResidueCard
