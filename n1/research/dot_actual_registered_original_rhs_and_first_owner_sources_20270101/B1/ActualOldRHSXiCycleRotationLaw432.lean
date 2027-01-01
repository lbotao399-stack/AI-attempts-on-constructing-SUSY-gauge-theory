import OriginalActualRepairCyclicSymmetry851
import ActualOldRHSXiCycleCoordinateTransport432

/-! Cyclic insertion law invariant under the actual start shift,
not arbitrary site permutations. Prove full finite rotation
from the compiled single-step positional cyclic identity. -/
namespace XuGap.ActualRepairColorWord851
noncomputable section

def actualOldRHSXiRotateOnce432 {A:Type}:List A→List A
  | []=>[]
  | x::xs=>xs++[x]

theorem actualOldRHSXiCycleRotateOnceWeight432 (w:List Color):
    C (actualOldRHSXiRotateOnce432 w)=C w:=by
  cases w with
  | nil=>rfl
  | cons x xs=>exact (Crotate x xs).symm

theorem actualOldRHSXiCycleRotateIterateWeight432 (w:List Color)(j:ℕ):
    C ((actualOldRHSXiRotateOnce432^[j]) w)=C w:=by
  induction j with
  | zero=>rfl
  | succ j ih=>rw [Function.iterate_succ_apply',actualOldRHSXiCycleRotateOnceWeight432,ih]

theorem actualOldRHSXiRotateWordOnce432(q:ℕ)[NeZero q](w:Words q):
    List.ofFn (fun k:Fin q=>w(k+1))=actualOldRHSXiRotateOnce432 (List.ofFn w):=by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rw [List.ofFn_succ,actualOldRHSXiRotateOnce432]
  apply List.ext_get
  · simp
  · intro k hk hk'
    by_cases h:k<r
    · simp [List.get_append_left,h]
      congr 1
      apply Fin.ext
      simp [Fin.val_add,Nat.mod_eq_of_lt (by omega : k+1<r+1)]
    · have he:k=r:=by simpa using hk;omega
      subst k
      simp [Fin.val_add]

theorem actualOldRHSXiCycleRotateLaw432(q:ℕ)[NeZero q](w:Words q)(j:ℕ):
    cycLaw q (fun k:Fin q=>w(k+(j:Fin q)))=cycLaw q w:=by
  induction j generalizing w with
  | zero=>simp
  | succ j ih=>
    have he:(fun k:Fin q=>w(k+(j+1:ℕ)))=
        (fun k:Fin q=>(fun i:Fin q=>w(i+1))(k+(j:Fin q))):=by
      funext k
      congr 1
      simp [Nat.cast_add,add_assoc]
    rw [he,ih]
    unfold cycLaw
    rw [actualOldRHSXiRotateWordOnce432,actualOldRHSXiCycleRotateOnceWeight432]

theorem actualOldRHSXiCycleRotateLawFin432(q:ℕ)[NeZero q](w:Words q)(j:Fin q):
    cycLaw q (fun k:Fin q=>w(k+j))=cycLaw q w:=by
  simpa using actualOldRHSXiCycleRotateLaw432 q w j.val

end
end XuGap.ActualRepairColorWord851
