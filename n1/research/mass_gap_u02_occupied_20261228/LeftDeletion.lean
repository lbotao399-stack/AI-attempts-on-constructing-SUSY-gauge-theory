import XuGap.OccupiedCharacteristic

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Left exterior deletion with its positional sign
-/

variable {I : Type}

theorem prepend (u : Test I) (a : Bra I) : gen u * a = raw u (parity a) := by
  induction a using CliffordAlgebra.right_induction with
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one,Algebra.mul_smul_comm,mul_one,map_smul,
      parity_empty,map_smul,raw_apply,one_mul]
  | add a b h k => rw [mul_add,h,k,map_add,map_add]
  | mul_ι v a h =>
    change gen u * raw v a = raw u (parity (raw v a))
    rw [parity_raw,map_neg,raw_anti _ u,neg_neg,raw_apply,← mul_assoc,h]
    rfl

def letters (l : List (Test I)) : Bra I := (l.map gen).prod

theorem letters_cons (u : Test I) (l : List (Test I)) :
    letters (u::l) = gen u * letters l := rfl

theorem letters_blade {k : ℕ} (f : Fin k → Test I) :
    letters (List.ofFn f) = blade f := by
  rw [letters,List.map_ofFn,blade,ExteriorAlgebra.ιMulti_apply]
  rfl

variable [Fintype I]

def leftErase (z : Test I) : Acting I := parity.comp (remove z)

theorem leftErase_empty (z : Test I) : leftErase z 1 = 0 := by
  rw [leftErase,LinearMap.comp_apply,remove_empty,map_zero]

theorem leftErase_step (z u : Test I) (a : Bra I) :
    leftErase z (gen u * a) = (z ⬝ᵥ u) • a - gen u * leftErase z a := by
  rw [prepend,prepend,leftErase,LinearMap.comp_apply,LinearMap.comp_apply,remove_raw,
    map_sub,map_smul,parity_parity,parity_raw,parity_remove,parity_parity,
    map_neg,neg_neg,parity_parity]

theorem leftErase_sum (z : Test I) (l : List (Test I)) :
    leftErase z (letters l) =
      ∑ i : Fin l.length, ((-1:ℂ)^i.val * (z ⬝ᵥ l.get i)) • letters (l.eraseIdx i.val) := by
  induction l with
  | nil => simp [letters,leftErase_empty]
  | cons u l ih =>
    rw [letters_cons,leftErase_step,ih,Finset.mul_sum]
    erw [Fin.sum_univ_succ (n := l.length)]
    simp only [Fin.val_zero,pow_zero,List.get_cons_zero,one_mul,List.eraseIdx_zero,
      Fin.val_succ,List.get_cons_succ',List.tail_cons,List.eraseIdx_cons_succ,letters_cons,
      pow_succ,mul_neg_one,neg_mul,neg_smul,Algebra.mul_smul_comm,sum_neg_distrib,
      sub_eq_add_neg]

#print axioms XuGap.OriginalMeasure.Occupied.prepend
#print axioms XuGap.OriginalMeasure.Occupied.letters_cons
#print axioms XuGap.OriginalMeasure.Occupied.letters_blade
#print axioms XuGap.OriginalMeasure.Occupied.leftErase_empty
#print axioms XuGap.OriginalMeasure.Occupied.leftErase_step
#print axioms XuGap.OriginalMeasure.Occupied.leftErase_sum

end XuGap.OriginalMeasure.Occupied
