import XuGap.OriginalChiralSelection

/-!
# A separate auxiliary pair of copies in the original order

The auxiliary integral will implement the invertible contact subtraction.
The entire first copy remains present, including its zero modes.
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {N k : ℕ} {I : Type*}

def jointRows (B F : Matrix (Fin k) I ℂ) : Matrix (Fin k) (I ⊕ I) ℂ :=
  Matrix.of fun i => Sum.elim (B i) (F i)

def firstRow : (I → ℂ) →ₗ[ℂ] (I ⊕ I → ℂ) where
  toFun u := Sum.elim u 0
  map_add' u v := by funext i; cases i <;> simp
  map_smul' a u := by funext i; cases i <;> simp

def jointOrder (o : I ≃ Fin N) : I ⊕ I ≃ Fin (N+N) :=
  (sumCongr o o).trans finSumFinEquiv

def jointForm (A E : CBlock I) : CBlock (I ⊕ I) := fromBlocks A 0 0 E

def jointWord (o : I ≃ Fin N) (A E : CBlock I) (B F : Matrix (Fin k) I ℂ) : ℂ :=
  slotWord (jointOrder o) (jointForm A E) (jointRows B F)

theorem jointForm_skew {A E : CBlock I} (ha : Aᵀ = -A) (he : Eᵀ = -E) :
    (jointForm A E)ᵀ = -jointForm A E := by
  rw [jointForm,fromBlocks_transpose,ha,he,transpose_zero]
  ext i j
  cases i <;> cases j <;> simp

theorem firstRow_apply (B : Matrix (Fin k) I ℂ) (j : Fin k) :
    jointRows B 0 j = firstRow (B j) := rfl

theorem firstRow_single [DecidableEq I] (i : I) :
    firstRow (Pi.single i 1) = Pi.single (Sum.inl i) (1:ℂ) := by
  funext j
  cases j <;> simp [firstRow,Pi.single_apply]

theorem jointRows_append (B : Matrix (Fin k) I ℂ) (u v : I → ℂ) :
    jointRows (appendedRows B u v) 0 =
      appendedRows (jointRows B 0) (firstRow u) (firstRow v) := by
  ext i j
  refine Fin.addCases (m := k) (n := 2) ?_ ?_ i
  · intro a
    simp only [firstRow_apply,appendedRows,Fin.append_left]
  intro a
  fin_cases a <;> simp [appendedRows,jointRows,firstRow] <;> rfl

theorem firstRow_form (A E : CBlock I) (i : I) : firstRow (A i) = jointForm A E (Sum.inl i) := by
  funext j
  cases j <;> rfl

end XuGap

#print axioms XuGap.jointForm_skew
#print axioms XuGap.firstRow_apply
#print axioms XuGap.firstRow_single
#print axioms XuGap.jointRows_append
#print axioms XuGap.firstRow_form
