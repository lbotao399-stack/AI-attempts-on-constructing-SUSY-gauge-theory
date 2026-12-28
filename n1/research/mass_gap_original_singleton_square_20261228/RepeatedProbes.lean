import XuGap.MixedSymmetry
import XuGap.RepeatZero

/-!
# Symmetry and exclusion for both sides of Square
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n : ℕ} [NeZero n]

theorem occupation_perm (D Z : Op n)
    {a b : List (PairLabel n)} (h : a.Perm b) : occupation D Z a = occupation D Z b := by
  have he (x : PairLabel n) (l : List (PairLabel n)) (W : Op n) :
      occupation D W (x::l) = occupation D (W + x.gram) l - occupation D W l := by
    rw [occupation_insert,add_sub_cancel_left]
  induction h generalizing Z with
  | nil => rfl
  | cons x _ ih => rw [he,he,ih,ih]
  | swap x y l =>
    simp only [he,add_right_comm Z x.gram y.gram]
    ring
  | trans _ _ h k => exact (h Z).trans (k Z)

theorem occupation_repeat (D : Op n) : repeatZero (occupation D 0) where
  perm h := occupation_perm _ _ h
  zero x l := by
    have := slotCount_pos n
    simp only [occupation,pairedIntegral,pairRows,TestWord.attach,jointRows_two,
      appendedRows_repeat (jointOrder (slotOrder n)) (by omega),mul_zero]

def amplitudeSquare (D : Op n) (l : List (Slot n → ℂ)) : ℂ :=
  Complex.normSq (amplitude D l)

theorem amplitude_repeat {D : Op n} (hd : pairShape D) : repeatZero (amplitudeSquare D) where
  perm h := joint_norm_permutation (slotOrder n) (slotCount_pos n)
    (hd.skew (pairShape_zero n)) (jointJ_bar n) (originalJ_orthogonal n)
    (originalJ_det n) (hd.real (pairShape_zero n)) (h.map centeredRow)
  zero x l := by
    have hn := slotCount_pos n
    have hz : exteriorPair (centeredRow x) (centeredRow x) = 0 := sub_self _
    simp only [amplitudeSquare,amplitude,List.map_cons]
    rw [singleValue_two (jointOrder (slotOrder n)) (by omega),hz,add_zero,sub_self,
      map_zero,Complex.ofReal_zero]

end XuGap

#print axioms XuGap.occupation_perm
#print axioms XuGap.occupation_repeat
#print axioms XuGap.amplitude_repeat
