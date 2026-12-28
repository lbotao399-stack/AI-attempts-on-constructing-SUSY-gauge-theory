import XuGap.DoubleLabel

/-!
# Summing over all four occupations of each label

The two occurrences with exactly one chosen row are separate.
The empty choice and the choice of both are included once each.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {I X : Type*} (p : X → ReplicaProbe I)

def fullChoices : List X → List (List (I → ℂ))
  | [] => [[]]
  | x::l =>
    let L := fullChoices l
    L ++ L.map (List.cons (p x).1) ++ L.map (List.cons (p x).2) ++
      L.map (fun a => (p x).1 :: (p x).2 :: a)

theorem fullChoices_num (l : List X) : (fullChoices p l).length = 4^l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [fullChoices,List.length_append,List.length_map,ih,List.length_cons,pow_succ]
    ring

theorem fullChoices_step (F : List (I → ℂ) → ℂ) (x : X) (l : List X) :
    ((fullChoices p (x::l)).map F).sum =
    ((fullChoices p l).map (admitBoth F (p x).1 (p x).2)).sum := by
  unfold admitBoth
  simp only [fullChoices,List.map_append,List.map_map,List.sum_append,
    Function.comp_def,List.sum_map_add]

theorem fullChoices_square (l : List X) (F : List (I → ℂ) → ℂ) (P : List X → ℂ)
    (hf : repeatZero F) (hp : repeatZero P) (h : ∀ a, oneSum p F a = splitSum P a) :
    ((fullChoices p l).map F).sum = (l.sublists'.map P).sum ^ 2 := by
  induction l generalizing F P with
  | nil =>
    simpa [fullChoices,sq,oneSum,splitSum,slotChoices,divisions] using h []
  | cons x l ih =>
    rw [fullChoices_step,ih _ _ (hf.both (p x).1 (p x).2) (hp.pair x)
      (square_close p F P hf hp h x),List.sublists'_cons,List.map_append,
      List.sum_append,List.map_map]
    unfold admitPair
    rw [List.sum_map_add]
    rfl

end XuGap

#print axioms XuGap.fullChoices_num
#print axioms XuGap.fullChoices_step
#print axioms XuGap.fullChoices_square
