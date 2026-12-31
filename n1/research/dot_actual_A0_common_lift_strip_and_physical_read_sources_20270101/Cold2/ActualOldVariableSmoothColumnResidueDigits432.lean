import ActualFirstVariableSameXBank432

/-! Actual current variable smooth column residue count, exactly the
same m boxes of ActualFirstVariableOffsetChoice. One free digit is
solved in each coordinate. No collapse of path labels, no physical
hard-two factor. Source only; native replay separate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable (L m : ℕ) [NeZero L]

def actualVariableDigitTailSum432
    (d : ActualFirstVariableOffsetChoice L m) (i : Fin 4) : ZMod L :=
  ∑ j : Fin m, ((d j i).val : ZMod L) - (((L-1)/2 : ℕ) : ZMod L)

def actualVariableDigitSolvedHead432
    (r : Fin 4 → ZMod L) (d : ActualFirstVariableOffsetChoice L m)
    (i : Fin 4) : Fin L :=
  ⟨((-r i - actualVariableDigitTailSum432 L m d i) +
      (((L-1)/2 : ℕ) : ZMod L)).val, ZMod.val_lt _⟩

abbrev ActualVariableLiveResidueDigits432 (r : Fin 4 → ZMod L) :=
  {d : ActualFirstVariableOffsetChoice L (m+1) //
    ∀ i : Fin 4, r i + (actualFirstVariableOffset L (m+1) d i : ZMod L)=0}

theorem actualVariableOffsetHeadTail432
    (d : ActualFirstVariableOffsetChoice L (m+1)) (i : Fin 4) :
    (actualFirstVariableOffset L (m+1) d i : ZMod L)=
      ((d 0 i).val : ZMod L) - (((L-1)/2 : ℕ) : ZMod L) +
      actualVariableDigitTailSum432 L m (fun j=>d j.succ) i := by
  unfold actualFirstVariableOffset actualVariableDigitTailSum432
  push_cast
  rw [Fin.sum_univ_succ]

/-- Literal first digit solver for the actual current column
four coordinates; all remaining m tuple choices remain distinct. -/
def actualVariableLiveResidueDigitEquiv432
    (r : Fin 4 → ZMod L) :
    ActualFirstVariableOffsetChoice L m ≃
      ActualVariableLiveResidueDigits432 L m r where
  toFun d:=⟨Fin.cases (actualVariableDigitSolvedHead432 L m r d) d, by
    intro i
    rw [actualVariableOffsetHeadTail432]
    simp only [Fin.cases_zero,Fin.cases_succ]
    unfold actualVariableDigitSolvedHead432
    simp only [ZMod.natCast_zmod_val]
    ring⟩
  invFun d:=fun j=>d.val j.succ
  left_inv d:=by
    funext j i
    rfl
  right_inv d:=by
    apply Subtype.ext
    funext j i
    refine Fin.cases ?_ (fun k=>?_) j
    · apply Fin.ext
      have he:=d.property i
      rw [actualVariableOffsetHeadTail432 L m d.val i] at he
      have hc : (-r i -
          actualVariableDigitTailSum432 L m (fun j=>d.val j.succ) i) +
          (((L-1)/2 : ℕ) : ZMod L)=((d.val 0 i).val : ZMod L) := by
        linear_combination -he
      simp [actualVariableDigitSolvedHead432,hc,ZMod.val_natCast,
        Nat.mod_eq_of_lt (d.val 0 i).isLt]
    · rfl

theorem actualVariableLiveResidueDigitCard432 (r : Fin 4 → ZMod L) :
    Fintype.card (ActualVariableLiveResidueDigits432 L m r)=L^(4*m) := by
  classical
  have h:=Fintype.card_congr (actualVariableLiveResidueDigitEquiv432 L m r)
  rw [←h]
  simp [ActualFirstVariableOffsetChoice,pow_mul]

/-- The exact 24 order labels remain independent of the digit
residue constraint; each is a separate original physical path. -/
theorem actualVariableLiveResiduePathCard432 (r : Fin 4 → ZMod L) :
    Fintype.card (ActualVariableLiveResidueDigits432 L m r × Equiv.Perm (Fin 4)) =
      L^(4*m)*24 := by
  rw [Fintype.card_prod,actualVariableLiveResidueDigitCard432]
  norm_num [Fintype.card_perm]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualVariableLiveResidueDigitCard432
#print axioms Step17Source.Occupied.Marked.actualVariableLiveResiduePathCard432
