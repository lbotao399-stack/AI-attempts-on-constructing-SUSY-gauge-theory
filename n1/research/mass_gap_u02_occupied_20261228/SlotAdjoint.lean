import XuGap.CoefficientForm

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The adjoint in coefficient coordinates

Move one requested slot to the end. Every earlier subword is free
of that slot. Its cancellation with the final contraction then
uses the positive sign in the mixed anticommutator.
-/

variable {I : Type} [DecidableEq I]

omit [DecidableEq I] in
theorem raw_repeat (u : Test I) (a : Bra I) : raw u (raw u a) = 0 := by
  rw [raw_apply,raw_apply,mul_assoc,gen,ExteriorAlgebra.ι_sq_zero,mul_zero]

structure AllSlots (l : List I) : Prop where
  nodup : l.Nodup
  covers : ∀ i, i ∈ l

variable [Fintype I]

theorem unit_pairing (i j : I) :
    unitRow i ⬝ᵥ unitRow j = if i = j then 1 else 0 := by
  simp [unitRow,Pi.single_apply,eq_comm]

theorem adjoint_last (l : List I) (i : I) (hi : i ∉ l) (F G : Ket I)
    (a : Bra I) (h : remove (unitRow i) a = 0) :
    formAt (F.comp (raw (unitRow i))) G (l ++ [i]) a =
      formAt F (G.comp (remove (unitRow i))) (l ++ [i]) a := by
  induction l generalizing a with
  | nil =>
    simp only [List.nil_append,formAt,LinearMap.comp_apply,raw_repeat,remove_raw,
      unit_pairing,if_true,h,map_zero,one_smul,sub_zero,mul_zero,zero_mul,add_zero,zero_add]
  | cons j l ih =>
    rw [List.mem_cons,not_or] at hi
    rw [List.cons_append,formAt,formAt,ih hi.2 _ h,ih hi.2]
    rw [remove_raw,h,unit_pairing,if_neg hi.1,map_zero,zero_smul,sub_zero]

theorem adjoint_slot {l : List I} (h : AllSlots l) (i : I) (F G : Ket I) :
    formAt (F.comp (raw (unitRow i))) G l 1 =
      formAt F (G.comp (remove (unitRow i))) l 1 := by
  have p : l.Perm (l.erase i ++ [i]) :=
    (List.perm_cons_erase (h.covers i)).trans
      (List.perm_append_comm (l₁ := [i]) (l₂ := l.erase i))
  rw [form_perm _ _ p,form_perm F _ p]
  exact adjoint_last _ i h.nodup.not_mem_erase _ _ _ (remove_empty _)

#print axioms XuGap.OriginalMeasure.Occupied.raw_repeat
#print axioms XuGap.OriginalMeasure.Occupied.unit_pairing
#print axioms XuGap.OriginalMeasure.Occupied.adjoint_last
#print axioms XuGap.OriginalMeasure.Occupied.adjoint_slot

end XuGap.OriginalMeasure.Occupied
