import XuGap.ExteriorContact

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Removing a row and restoring the same slot

The two transport signs cancel. This calculation takes place in
the exterior algebra before evaluation on any field.
-/

open Function
variable {I : Type} {k : ℕ}

theorem snoc_update (f : Fin k → Test I) (u v : Test I) (j : Fin k) :
    update (Fin.snoc (α := fun _ : Fin (k+1) => Test I) f v) j.castSucc u = Fin.snoc (update f j u) v := by
  funext i
  induction i using Fin.lastCases with
  | last => rw [update_of_ne (Fin.castSucc_ne_last j).symm,Fin.snoc_last,Fin.snoc_last]
  | cast j => simp [update_apply]

theorem snoc_last_update (f : Fin k → Test I) (u v : Test I) :
    update (Fin.snoc (α := fun _ : Fin (k+1) => Test I) f v) (Fin.last k) u = Fin.snoc f u := by
  funext i
  induction i using Fin.lastCases with
  | last => simp
  | cast j => simp

variable [Fintype I]

theorem exterior_replace (z u : Test I) (f : Fin k → Test I) :
    raw u (remove z (blade f)) =
      ∑ j, (z ⬝ᵥ f j) • blade (update f j u) := by
  induction k with
  | zero => simp only [blade_nil,remove_empty,map_zero,univ_eq_empty,sum_empty]
  | succ k ih =>
    obtain ⟨g,v,rfl⟩ : ∃ (g : Fin k → Test I) (v : Test I), f = Fin.snoc g v :=
      ⟨Fin.init f, f (Fin.last k), (Fin.snoc_init_self f).symm⟩
    rw [blade_snoc,← raw_apply,remove_raw,map_sub,map_smul,raw_anti,sub_neg_eq_add,
      ih,map_sum,Fin.sum_univ_castSucc,add_comm]
    simp only [map_smul,raw_apply,Fin.snoc_castSucc,Fin.snoc_last,
      snoc_last_update,snoc_update,blade_snoc]

theorem exterior_contact (z u : Test I) (f : Fin k → Test I) :
    remove z (blade (Fin.snoc f u)) =
      (z ⬝ᵥ u) • blade f - ∑ j, (z ⬝ᵥ f j) • blade (update f j u) := by
  rw [blade_snoc,← raw_apply,remove_raw,exterior_replace]

#print axioms XuGap.OriginalMeasure.Occupied.snoc_update
#print axioms XuGap.OriginalMeasure.Occupied.snoc_last_update
#print axioms XuGap.OriginalMeasure.Occupied.exterior_replace
#print axioms XuGap.OriginalMeasure.Occupied.exterior_contact

end XuGap.OriginalMeasure.Occupied
