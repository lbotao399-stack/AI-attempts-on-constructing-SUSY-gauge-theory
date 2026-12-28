import XuGap.LeftDeletion

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# From a right equation to the signed deletion of each surviving field

The left coefficient of the first spectator has sign +1. The
definition includes the minus sign from the right-to-left move.
-/

variable {I : Type} [Fintype I] {V : Ket I} {u z : Test I}

def Deletes (V : Ket I) (u z : Test I) : Prop :=
  ∀ a, V (raw u a) = -V (remove z a)

theorem Deletes.prepend (h : Deletes V u z) (a : Bra I) :
    V (gen u * a) = V (leftErase z a) := by
  rw [Occupied.prepend,h,leftErase,LinearMap.comp_apply,parity_remove,map_neg]

theorem Deletes.ordered (h : Deletes V u z) (l : List (Test I)) :
    V (letters (u::l)) = ∑ i : Fin l.length, (-1:ℂ)^i.val *
      (z ⬝ᵥ l.get i) * V (letters (l.eraseIdx i.val)) := by
  rw [letters_cons,h.prepend,leftErase_sum,map_sum]
  simp only [map_smul,smul_eq_mul]

theorem Deletes.apart (h : Deletes V u z) (l : List (Test I))
    (t : ∀ f ∈ l, z ⬝ᵥ f = 0) : V (letters (u::l)) = 0 := by
  rw [h.ordered]
  exact sum_eq_zero fun i _ => by rw [t (l.get i) (List.get_mem _ _),mul_zero,zero_mul]

theorem Deletes.ordered_tail (h : Deletes V u z) (l : List (Test I)) :
    V (letters (l ++ [u])) =
      ∑ i : Fin l.length, (-1:ℂ)^l.length * ((-1:ℂ)^i.val *
        (z ⬝ᵥ l.get i) * V (letters (l.eraseIdx i.val))) := by
  have t : V (letters (l ++ [u])) = (-1:ℂ)^l.length * V (letters (u::l)) := by
    have d : parity (letters l) = (-1:ℂ)^l.length • letters l := by
      have g := parity_blade (I := I) l.get
      rwa [← letters_blade,List.ofFn_get] at g
    rw [letters_cons,Occupied.prepend,d,map_smul,map_smul,smul_eq_mul,← mul_assoc,
      ← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul,raw_apply]
    simp [letters]
  rw [t,h.ordered,Finset.mul_sum]

#print axioms XuGap.OriginalMeasure.Occupied.Deletes.prepend
#print axioms XuGap.OriginalMeasure.Occupied.Deletes.ordered
#print axioms XuGap.OriginalMeasure.Occupied.Deletes.apart
#print axioms XuGap.OriginalMeasure.Occupied.Deletes.ordered_tail

end XuGap.OriginalMeasure.Occupied
