import XuGap.DeletionRule

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Exact ordered contact recursion for every finite list

The head either passes to the uncontracted reading or deletes
one other occurrence. The latter term includes the ordered sign
and the product acts on the remaining slots.
-/

variable {I : Type} [Fintype I] {P : Bra I} {d : Test I → Test I}
    (h : Shear P d)
include h

theorem Shear.parity_action (a : Bra I) :
    sourceAction P (parity a) = parity (sourceAction P a) := by
  induction a using CliffordAlgebra.right_induction with
  | algebraMap r =>
    simp only [Algebra.algebraMap_eq_smul_one,map_smul,parity_empty,h.empty]
  | add a b ia ib => rw [map_add,map_add,ia,ib,map_add,map_add]
  | mul_ι u a ih =>
    change sourceAction P (parity (raw u a)) = parity (sourceAction P (raw u a))
    rw [parity_raw,map_neg,h.field,h.field,ih,map_add,parity_raw,parity_remove,neg_add]

theorem Shear.deletion (z : Test I) (a : Bra I) :
    sourceAction P (leftErase z a) = leftErase z (sourceAction P a) := by
  rw [leftErase,LinearMap.comp_apply,LinearMap.comp_apply,h.parity_action,h.contract]

theorem Shear.prepend (u : Test I) (a : Bra I) :
    sourceAction P (gen u * a) =
      gen u * sourceAction P a - sourceAction P (leftErase (d u) a) := by
  rw [Occupied.prepend,Occupied.prepend,h.field,h.parity_action,h.deletion,leftErase,
    LinearMap.comp_apply,parity_remove,sub_neg_eq_add]

theorem Shear.unfold (u : Test I) (l : List (Test I)) (W : Ket I) :
    times P W (letters (u::l)) =
      times P (W.comp (LinearMap.mulLeft ℂ (gen u))) (letters l) -
      ∑ i : Fin l.length, (-1:ℂ)^i.val *
        (d u ⬝ᵥ l.get i) * times P W (letters (l.eraseIdx i.val)) := by
  rw [letters_cons,times,LinearMap.comp_apply,h.prepend,map_sub]
  change _ - times P W (leftErase _ _) = _
  rw [leftErase_sum,map_sum]
  simp only [times,LinearMap.comp_apply,LinearMap.mulLeft_apply,map_smul,smul_eq_mul]

theorem Shear.untouched (l : List (Test I))
    (q : l.Pairwise (fun u v => d u ⬝ᵥ v = 0)) : sourceAction P (letters l) = letters l := by
  induction l with
  | nil => exact h.empty
  | cons u l ih =>
    rw [List.pairwise_cons] at q
    have t : leftErase (d u) (letters l) = 0 := by
      rw [leftErase_sum]
      exact sum_eq_zero fun i _ => by rw [q.1 _ (List.get_mem _ i),mul_zero,zero_smul]
    rw [letters_cons,h.prepend,t,map_zero,sub_zero,ih q.2]

#print axioms XuGap.OriginalMeasure.Occupied.Shear.parity_action
#print axioms XuGap.OriginalMeasure.Occupied.Shear.deletion
#print axioms XuGap.OriginalMeasure.Occupied.Shear.prepend
#print axioms XuGap.OriginalMeasure.Occupied.Shear.unfold
#print axioms XuGap.OriginalMeasure.Occupied.Shear.untouched

end XuGap.OriginalMeasure.Occupied
