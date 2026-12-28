import XuGap.ExteriorResponse

/-!
# One ordered row and two consecutive rows

Lists are read from the tail when accumulating rows. This convention
is used on both replicas, before taking any norm.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {I : Type*} {N k : ℕ}

def snocRow (B : Matrix (Fin k) I ℂ) (u : I → ℂ) : Matrix (Fin (k+1)) I ℂ :=
  Matrix.of (Fin.snoc B u)

theorem snocRow_pair (B : Matrix (Fin k) I ℂ) (u v : I → ℂ) :
    snocRow (snocRow B u) v = appendedRows B u v := by
  ext i j
  refine Fin.addCases (m := k) (n := 2) ?_ ?_ i
  · intro a
    have h : a.castAdd 2 = a.castSucc.castSucc := Fin.ext rfl
    rw [appendedRows,Fin.append_left,h]
    simp [snocRow]
  intro a
  rw [appendedRows,Fin.append_right]
  fin_cases a
  · change snocRow (snocRow B u) v (Fin.natAdd k (0 : Fin 2)) j = u j
    have h : Fin.natAdd k (0 : Fin 2) = (Fin.last k).castSucc := Fin.ext (by simp)
    rw [h]
    simp [snocRow]
  change snocRow (snocRow B u) v (Fin.natAdd k (1 : Fin 2)) j = v j
  have h : Fin.natAdd k (1 : Fin 2) = Fin.last (k+1) := Fin.ext (by simp)
  rw [h]
  simp [snocRow]

def TestWord.push (w : TestWord I) (u : I → ℂ) : TestWord I :=
  ⟨w.size + 1,snocRow w.rows u⟩

def singleRows : List (I → ℂ) → TestWord I
  | [] => blankWord _
  | u::l => (singleRows l).push u

def singleValue (o : I ≃ Fin N) (A : CBlock I) (l : List (I → ℂ)) :=
  slotWord o A (singleRows l).rows

theorem singleValue_one (o : I ≃ Fin N) (hn : 0 < N) {m : ℕ} (hm : m*2 = N)
    (A : CBlock I) (u : I → ℂ) : singleValue o A [u] = 0 := by
  simp only [singleValue,singleRows,blankWord,TestWord.push]
  exact slotWord_missing o hn _ _ (by omega)

theorem singleValue_two [Fintype I] [DecidableEq I] (o : I ≃ Fin N) (hn : 0 < N)
    (A : CBlock I) (u v : I → ℂ) (l : List (I → ℂ)) :
    singleValue o A (u::v::l) =
    singleValue o (A + exteriorPair v u) l - singleValue o A l := by
  simp only [singleValue,singleRows,TestWord.push,snocRow_pair]
  exact (wedgeStep_word o hn v u A (singleRows l).rows).symm

theorem singleValue_flip [Fintype I] [DecidableEq I] (o : I ≃ Fin N) (hn : 0 < N)
    (A : CBlock I) (u v : I → ℂ) (l : List (I → ℂ)) :
    singleValue o A (u::v::l) =
    -(singleValue o (A + exteriorPair u v) l - singleValue o A l) := by
  rw [← singleValue_two o hn A v u l]
  simp only [singleValue,singleRows,TestWord.push,snocRow_pair]
  exact slotWord_flip o hn _ _ _ _

end XuGap

#print axioms XuGap.snocRow_pair
#print axioms XuGap.singleValue_one
#print axioms XuGap.singleValue_two
#print axioms XuGap.singleValue_flip
