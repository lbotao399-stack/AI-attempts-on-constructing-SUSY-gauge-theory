import XuGap.Sprint01MassGenerator
import XuGap.Sprint01UniformWard

/-!
# Counting live slots after normal ordering

On a centered word the mass generator contributes the bare marked
coefficient minus one half of the word length times the original read.
The three-legged force therefore has different factors on its four,
two and zero surviving fields.
-/
noncomputable section
namespace XuGap.Sprint01
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied

variable {n : ℕ}

theorem wordGenerator (l : List (Test (Slot n))) (V : Ket (Slot n)) :
    actWord (slotX n) l (massGenerator n V) =
      massGenerator n (actWord (slotX n) l V) -
        ((l.length:ℂ)/2) • actWord (slotX n) l V := by
  induction l with
  | nil => simp only [emptyWord, List.length_nil, Nat.cast_zero, zero_div, zero_smul, sub_zero]
  | cons f l ih =>
    rw [actWord_cons, actWord_cons, ih, map_sub, map_smul, ← Module.End.mul_apply,
      xGenerator, LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply,
      List.length_cons, Nat.cast_add, Nat.cast_one]
    module

theorem wordMarked (l : List (Test (Slot n))) (V : Ket (Slot n)) :
    actWord (slotX n) l (uniformMark n V) =
      uniformMark n (actWord (slotX n) l V) := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    rw [actWord_cons, actWord_cons, ih, ← Module.End.mul_apply, markedX, Module.End.mul_apply]

variable [NeZero n] (e : Even n)

theorem counted (e : Even n) (l : List (Test (Slot n))) (V : Ket (Slot n)) :
    fockForm (reference n) (actWord (slotX n) l (massGenerator n V)) =
    fockForm (reference n) (actWord (slotX n) l (uniformMark n V)) -
      (l.length:ℂ)/2 * fockForm (reference n) (actWord (slotX n) l V) := by
  rw [wordGenerator, map_sub, map_smul, smul_eq_mul, generatorVacuum e, wordMarked]

theorem pairCount (V : Ket (Slot n)) (w i : Slot n) :
    (measured e).pair (massGenerator n V) w i =
      (measured e).pair (uniformMark n V) w i - (measured e).pair V w i := by
  have h := counted e [unitRow w,unitRow i] V
  norm_num only [List.length_cons, List.length_nil, Nat.cast_zero, Nat.cast_add, Nat.cast_one,
    zero_add, one_add_one_eq_two, div_self (by norm_num : (2:ℂ) ≠ 0), one_mul] at h
  exact h

theorem fourCount (V : Ket (Slot n)) (w i j k : Slot n) :
    (measured e).four (massGenerator n V) w i j k =
      (measured e).four (uniformMark n V) w i j k - 2 * (measured e).four V w i j k := by
  have h := counted e [unitRow w,unitRow i,unitRow j,unitRow k] V
  norm_num only [List.length_cons, List.length_nil] at h
  exact h

def liveLoss (x : Rows) := -2*x.Q + x.R + x.S

theorem countPacked (V : Ket (Slot n)) (A B : Slot n → Slot n → ℂ)
    (w i : Slot n) (E q : ℂ) :
    let d := measured e
    let x := pack d V A B w i E q
    let dx := pack d (uniformMark n V) A B w i E q
    let g := pack d (massGenerator n V) A B w i E q
    g.field 1 = dx.field 1 + x.F + liveLoss x := by
  let d := measured e
  have hf : contract A (d.four (massGenerator n V) w i) =
      contract A (d.four (uniformMark n V) w i) - 2 * contract A (d.four V w i) := by
    unfold contract d
    simp_rw [fourCount e]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hd (a b : Slot n) : dotRow B a (d.pair (massGenerator n V) b) =
      dotRow B a (d.pair (uniformMark n V) b) - dotRow B a (d.pair V b) := by
    simp only [dotRow, d, pairCount, mul_sub, Finset.sum_sub_distrib]
  have hv : d.L (massGenerator n V) = d.L (uniformMark n V) := generatorVacuum e V
  dsimp only [Rows.field, liveLoss, pack, singleRow]
  rw [hf, hd, hd, hv, pairCount]
  ring

end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.wordGenerator
#print axioms XuGap.Sprint01.wordMarked
#print axioms XuGap.Sprint01.counted
#print axioms XuGap.Sprint01.pairCount
#print axioms XuGap.Sprint01.fourCount
#print axioms XuGap.Sprint01.liveLoss
#print axioms XuGap.Sprint01.countPacked
