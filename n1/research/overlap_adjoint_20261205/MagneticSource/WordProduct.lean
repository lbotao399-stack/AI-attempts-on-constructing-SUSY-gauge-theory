import WordRead

/-!
# Two marked labels with their joint term and every extra ordered word
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}

/-- The singles share one expansion. J carries the two labels together.
R is the unmarked insertion after removing its constant one. -/
def markedWords (P Q J R : WordSum n) :=
  wordTimes (wordTimes P Q ++ J) (wordUnit n ++ R)

def spentWords (P Q E F J R : WordSum n) :=
  ((wordTimes E (Q++F) ++ wordTimes P F) ++ J) ++
    wordTimes (wordTimes (P++E) (Q++F) ++ J) R

theorem times_append_left (P Q J : WordSum n) :
    wordTimes (P++Q) J = wordTimes P J ++ wordTimes Q J := by
  simp [wordTimes]

theorem times_unit_right (P : WordSum n) : wordTimes P (wordUnit n) = P := by
  induction P with
  | nil => rfl
  | cons z P ih =>
    simp [wordTimes,wordUnit] at ih ⊢

variable [NeZero n] {U : Config n} {B : ℝ} {d : Band U B} {m : ℕ}

theorem right_add_read (Z : Reading d m) (l : List (Fields n)) (P Q J : WordSum n) :
    wordRead Z l (wordTimes P (Q++J)) =
    wordRead Z l (wordTimes P Q) + wordRead Z l (wordTimes P J) := by
  induction P with
  | nil => simp [wordTimes,wordRead]
  | cons z P ih =>
    simp only [wordTimes,List.flatMap_cons,List.map_append,wordRead_add] at ih ⊢
    rw [ih]
    abel

theorem exact_marked_read (Z : Reading d m) (l : List (Fields n))
    (P Q E F J R : WordSum n) :
    wordRead Z l (markedWords (P++E) (Q++F) J R) =
      wordRead Z l (wordTimes P Q) + wordRead Z l (spentWords P Q E F J R) := by
  rw [markedWords,right_add_read,times_unit_right,spentWords]
  simp only [times_append_left,wordRead_add,right_add_read]
  abel

def markedCost (p q e f j r : ℝ) :=
  e*(q+f)+p*f+j+((p+e)*(q+f)+j)*r

omit [NeZero n] in
theorem spent_cost (r : ℝ) (P Q E F J R : WordSum n) :
    wordCost r (spentWords P Q E F J R) =
      markedCost (wordCost r P) (wordCost r Q) (wordCost r E) (wordCost r F)
        (wordCost r J) (wordCost r R) := by
  simp only [spentWords,wordCost_append,wordCost_mul,markedCost]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.times_append_left
#print axioms XuGap.MagneticGrid.times_unit_right
#print axioms XuGap.MagneticGrid.right_add_read
#print axioms XuGap.MagneticGrid.exact_marked_read
#print axioms XuGap.MagneticGrid.spent_cost
