import ExactContacts.AllModes
import LatticeDag.Exchange
import XuGap.CenteredFields

/-! # Matching the exterior and physical orientations on all words -/

noncomputable section
open scoped Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap
namespace ExactContacts.Marked

variable {n : ℕ}

open LatticeDag.Exchange

def sources (l : List (Slot n)) : Fin l.length → Test (Slot n) :=
  fun i => unitRow (l.get i)

theorem products (l : List (Slot n)) : blade (sources l) = (l.map slot).prod := by
  rw [blade,ExteriorAlgebra.ιMulti_apply]
  exact congrArg List.prod ((List.map_ofFn (f := l.get) (g := slot)).symm.trans
    (congrArg (List.map slot) (List.ofFn_get l)))

theorem read_mon (l : List (Slot n)) : letters (mon l) = blade (sources l) := by
  rw [mon,map_list_prod,products,List.map_map]
  simp only [Function.comp_def,read_slot]

variable [NeZero n]

theorem read_all (M : Op n) (x : Obs n) :
    berezinOf M x = gaussian M (letters x) := by
  induction mem_mon x using Submodule.span_induction with
  | mem t h =>
    obtain ⟨l,rfl⟩ := h
    rw [berezinOf_mon,read_mon,gaussian_blade]
    apply congrArg
    funext j b
    simp [orderRows,orderRow,sources,unitRow,Pi.single_apply]
  | zero => simp only [map_zero]
  | add _ _ _ _ a b => simp only [map_add,a,b]
  | smul _ _ _ t => simp only [map_smul,t]

theorem stack_as_blade (l : List (Slot n)) :
    stack l = sourceAction (contact n) (blade (sources l.reverse)) := by
  rw [products]
  induction l with
  | nil =>
    rw [stack_nil,List.reverse_nil,List.map_nil,List.prod_nil]
    exact contact_shear.empty.symm
  | cons i l ih =>
    rw [stack_cons,ih,List.reverse_cons,List.map_append,List.prod_append,List.map_singleton,
      List.prod_singleton,step,← contact_move,raw_apply]
    rfl

theorem read_stack (M : Op n) (l : List (Slot n)) :
    gaussian M (stack l) = times (contact n) (gaussian M) (blade (sources l.reverse)) := by
  rw [stack_as_blade]
  rfl

end ExactContacts.Marked
