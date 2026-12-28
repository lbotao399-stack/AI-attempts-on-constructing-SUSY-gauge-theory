import XuGap.PairLabels
import Mathlib.Data.List.Sublists

/-!
# The whole subset expansion, with multiplicity
-/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n : ℕ} [NeZero n]

def occupation (D Z : Op n) (l : List (PairLabel n)) : ℂ :=
  pairCoeff l * pairedIntegral D Z (pairRows l).rows

theorem occupation_empty (D Z : Op n) : occupation D Z [] = gaugedPair D Z := by
  have he : jointRows (0 : Matrix (Fin 0) (Slot n) ℂ) 0 = 0 := by ext i; exact Fin.elim0 i
  rw [occupation,pairRows,blankWord,pairCoeff,one_mul,pairedIntegral,gaugedPair,pairTrace]
  dsimp only
  rw [he]

theorem occupation_insert (D Z : Op n) (x : PairLabel n) (l : List (PairLabel n)) :
    occupation D (Z + x.gram) l = occupation D Z l + occupation D Z (x :: l) := by
  have he := pairedIntegral_shift x.chiral D Z (pairRows l).rows 1
  rw [one_smul,Complex.ofReal_one,one_mul] at he
  simp only [occupation,PairLabel.gram,he,pairRows,pairCoeff,TestWord.attach,PairLabel.mate]
  ring

theorem occupation_expansion (D Z : Op n) (l : List (PairLabel n)) :
    gaugedPair D (Z + (l.map PairLabel.gram).sum) =
    (l.sublists'.map (occupation D Z)).sum := by
  induction l generalizing Z with
  | nil => simp [occupation_empty]
  | cons x xs ih =>
    have h : occupation D (Z + x.gram) = fun l =>
        occupation D Z l + (occupation D Z ∘ List.cons x) l :=
      funext (occupation_insert D Z x)
    rw [List.map_cons,List.sum_cons,← add_assoc,ih,h,List.sublists'_cons,
      List.map_append,List.sum_append,List.map_map,List.sum_map_add]

end XuGap

#print axioms XuGap.occupation_empty
#print axioms XuGap.occupation_insert
#print axioms XuGap.occupation_expansion
