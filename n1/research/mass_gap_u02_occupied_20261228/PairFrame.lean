import XuGap.RowMetric
import XuGap.FilledColumns

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Ordered symplectic frames of an occupied subspace

A vector row u stands for the column with the same coordinates.
Its partner has column −J bar u. The two rows of each pair are kept
adjacent, with the first one on the left.
-/

variable {n : ℕ} {P : Op n} {u v : Test (Slot n)}

def inSpace (P : Op n) (u : Test (Slot n)) : Prop := u ᵥ* Pᵀ = u

theorem inSpace.sub (h : inSpace P u) (g : inSpace P v) : inSpace P (u-v) := by
  unfold inSpace at *
  rw [Matrix.sub_vecMul,h,g]

theorem inSpace.scale (h : inSpace P u) (c : ℂ) : inSpace P (c • u) := by
  unfold inSpace at *
  rw [Matrix.vecMul_smul,h]

theorem inSpace.partner_mem (h : inSpace P u) (p : Quaternionic P) :
    inSpace P (partner u) := by
  have t := congrArg conjugated h
  rw [conjugated_right,Matrix.transpose_map,p.bar,Matrix.transpose_transpose] at t
  change (conjugated u ᵥ* Jslot n) ᵥ* Pᵀ = _
  rw [Matrix.vecMul_vecMul,← p.forward,← Matrix.vecMul_vecMul,t]
  rfl

def pairedRows : List (Test (Slot n)) → List (Test (Slot n))
  | [] => []
  | u::l => u :: partner u :: pairedRows l

def rowSpan (l : List (Test (Slot n))) := Submodule.span ℂ {u | u ∈ l}

def Away (u : Test (Slot n)) (l : List (Test (Slot n))) : Prop :=
  ∀ v ∈ l, rowMetric u v = 0

inductive RowFrame (P : Op n) : List (Test (Slot n)) → Prop
  | nil : RowFrame P []
  | cons {u l} : inSpace P u → rowMetric u u = 1 → Away u l →
      RowFrame P l → RowFrame P (u::l)

structure PairedFrame (P : Op n) (l : List (Test (Slot n))) : Prop where
  frame : RowFrame P (pairedRows l)
  spans : ∀ f, f ᵥ* Pᵀ ∈ rowSpan (pairedRows l)

theorem RowFrame.inside {l : List (Test (Slot n))} (h : RowFrame P l) :
    ∀ x ∈ l, inSpace P x := by
  induction h with
  | nil => simp
  | cons i _ _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact i
    · exact ih _ hx

#print axioms XuGap.OriginalMeasure.Occupied.inSpace.sub
#print axioms XuGap.OriginalMeasure.Occupied.inSpace.scale
#print axioms XuGap.OriginalMeasure.Occupied.inSpace.partner_mem
#print axioms XuGap.OriginalMeasure.Occupied.RowFrame.inside

end XuGap.OriginalMeasure.Occupied
