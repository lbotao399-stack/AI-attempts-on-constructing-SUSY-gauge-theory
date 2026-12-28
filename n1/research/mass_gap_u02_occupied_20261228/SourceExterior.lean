import XuGap.PhysicalContact
import XuGap.AlternatingRows
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The linear functional on the original exterior algebra

The bra starts at one. Appending rows on the right reads fields in
their original order. No rank restriction enters the linear extension.
-/

open ExteriorAlgebra
abbrev Test (I : Type) := I → ℂ
abbrev Bra (I : Type) := ExteriorAlgebra ℂ (Test I)
abbrev Ket (I : Type) := Module.Dual ℂ (Bra I)
abbrev Acting (I : Type) := Module.End ℂ (Bra I)

variable {I : Type} {k : ℕ}

def gen (u : Test I) : Bra I := ι ℂ u

def blade (f : Fin k → Test I) : Bra I := ιMulti ℂ k f

theorem blade_nil (f : Fin 0 → Test I) : blade f = 1 := ιMulti_zero_apply f

theorem blade_snoc (f : Fin k → Test I) (u : Test I) :
    blade (Fin.snoc f u) = blade f * gen u := by
  simp only [blade,ιMulti_apply, List.ofFn_succ',Function.comp_def,Fin.snoc_castSucc,
    Fin.snoc_last,List.concat_eq_append,List.prod_append,List.prod_singleton,gen]

theorem blade_append (f : Fin k → Test I) (u v : Test I) :
    blade (Fin.addCases f ![u,v]) = blade f * gen u * gen v := by
  simp only [blade,ιMulti_apply,List.ofFn_add,List.prod_append,
    Fin.addCases_left,Fin.addCases_right,List.ofFn_succ,List.ofFn_zero,
    List.prod_cons,List.prod_nil,mul_one,mul_assoc,gen]
  rfl

theorem blade_ext {F G : Ket I} (h : ∀ k (f : Fin k → Test I), F (blade f) = G (blade f)) :
    F = G := by
  apply (liftAlternatingEquiv (R := ℂ) (M := Test I) (N := ℂ)).symm.injective
  funext k
  apply AlternatingMap.ext
  exact h k

variable {n : ℕ} [NeZero n]
attribute [local instance] slot_nonzero

def slotMap (n : ℕ) : Test (Slot n) →ₗ[ℂ] Row (slotCount n) where
  toFun := orderRow
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fieldKet (U : Config n) (m : ℝ) : Ket (Slot n) :=
  liftAlternating (fun d =>
    (alternatingWord (orderedMatrix (majoranaMatrix U m)) d).compLinearMap (slotMap n))

theorem field_read (U : Config n) (m : ℝ) (f : Fin k → Test (Slot n)) :
    fieldKet U m (blade f) = fieldWord U m k f := by
  rw [fieldKet,blade,liftAlternating_apply_ιMulti]
  rfl

theorem field_empty (U : Config n) (m : ℝ) :
    fieldKet U m 1 = vacuum U m := by
  let f : Fin 0 → Test (Slot n) := fun j => Fin.elim0 j
  rw [← blade_nil f,field_read]
  exact fieldWord_empty _ _

#print axioms XuGap.OriginalMeasure.Occupied.blade_nil
#print axioms XuGap.OriginalMeasure.Occupied.blade_snoc
#print axioms XuGap.OriginalMeasure.Occupied.blade_append
#print axioms XuGap.OriginalMeasure.Occupied.blade_ext
#print axioms XuGap.OriginalMeasure.Occupied.field_read
#print axioms XuGap.OriginalMeasure.Occupied.field_empty

end XuGap.OriginalMeasure.Occupied
