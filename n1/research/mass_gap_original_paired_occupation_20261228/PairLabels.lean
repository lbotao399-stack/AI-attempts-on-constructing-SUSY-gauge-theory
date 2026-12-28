import XuGap.OriginalPairSign

/-!
# A list of chiral probes

Each occurrence is a separate label. Pair blocks are accumulated
from right to left. They have even degree. Their two rows always
remain in field order.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

structure PairLabel (n : ℕ) where
  row : Slot n → ℂ
  sign : ℤ
  unit : sign = 1 ∨ sign = -1
  grade : row ᵥ* chir = (sign : ℂ) • row

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem PairLabel.chiral (x : PairLabel n) : signedChiral x.row (x.sign : ℂ) := by
  refine ⟨?_,x.grade⟩
  rcases x.unit with h|h <;> simp [h]

def PairLabel.mate (x : PairLabel n) := partner (originalJ n) x.row

def PairLabel.gram (x : PairLabel n) := pairGram (originalJ n) x.row

structure TestWord (I : Type*) where
  size : ℕ
  rows : Matrix (Fin size) I ℂ

def blankWord (I : Type*) : TestWord I := ⟨0,0⟩

def TestWord.attach {I : Type*} (w : TestWord I) (u v : I → ℂ) : TestWord I :=
  ⟨w.size + 2,appendedRows w.rows u v⟩

def pairRows : List (PairLabel n) → TestWord (Slot n)
  | [] => blankWord _
  | x :: xs => (pairRows xs).attach x.row x.mate

def pairCoeff : List (PairLabel n) → ℂ
  | [] => 1
  | x :: xs => pairCoeff xs * -(x.sign:ℂ)

theorem pairRows_complete (l : List (PairLabel n)) :
    completeMarks n (pairRows l).rows (pairCoeff l) := by
  induction l with
  | nil => exact .empty
  | cons x xs ih => exact .step ih x.chiral

end XuGap

#print axioms XuGap.PairLabel.chiral
#print axioms XuGap.pairRows_complete
