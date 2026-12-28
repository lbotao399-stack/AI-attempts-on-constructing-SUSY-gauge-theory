import XuGap.RepeatZero

/-!
# A doubled label reads the contribution with both rows
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {I X : Type*} (p : X → ReplicaProbe I)
    (F : List (I → ℂ) → ℂ) (P : List X → ℂ)

def oneSum (l : List X) := ((slotChoices p l).map F).sum

def splitSum (l : List X) := ((divisions l).map fun d => P d.1 * P d.2).sum

theorem oneSum_step (x : X) (l : List X) :
    oneSum p F (x::l) =
      oneSum p (fun b => F ((p x).1 :: b)) l +
      oneSum p (fun b => F ((p x).2 :: b)) l := by
  rw [oneSum,slotChoices,List.map_append,List.sum_append,List.map_map,List.map_map]
  rfl

theorem oneSum_both (hf : repeatZero F) (x : X) (l : List X) :
    oneSum p (admitBoth F (p x).1 (p x).2) l =
      oneSum p F l + oneSum p F (x::l) + (1/2:ℂ) * oneSum p F (x::x::l) := by
  rw [oneSum_step p F x l,oneSum_step p F x (x::l),
      oneSum_step p _ x l,oneSum_step p _ x l]
  have h (b : List (I → ℂ)) : F ((p x).2::(p x).1::b) = F ((p x).1::(p x).2::b) :=
    hf.flip _ _ _
  unfold admitBoth
  simp only [oneSum,List.sum_map_add,hf.zero,h]
  generalize slotChoices p l = s
  have hz : (s.map fun _ => (0:ℂ)).sum = 0 := by simp
  rw [hz]
  ring

theorem splitSum_pair (hp : repeatZero P) (x : X) (l : List X) :
    splitSum (admitPair P x) l =
      splitSum P l + splitSum P (x::l) + (1/2:ℂ) * splitSum P (x::x::l) := by
  simp only [splitSum,divisions,List.map_append,List.sum_append,List.map_map,
    Function.comp_def,putFirst,putSecond,hp.zero,zero_mul,mul_zero,admitPair,add_mul,mul_add,
    List.sum_map_add]
  generalize divisions l = s
  have hz : (s.map fun _ => (0:ℂ)).sum = 0 := by simp
  rw [hz]
  ring

theorem square_close (hf : repeatZero F) (hp : repeatZero P)
    (h : ∀ l, oneSum p F l = splitSum P l) (x : X) (l : List X) :
    oneSum p (admitBoth F (p x).1 (p x).2) l = splitSum (admitPair P x) l := by
  rw [oneSum_both p F hf,splitSum_pair P hp,h,h,h]

end XuGap

#print axioms XuGap.oneSum_step
#print axioms XuGap.oneSum_both
#print axioms XuGap.splitSum_pair
#print axioms XuGap.square_close
