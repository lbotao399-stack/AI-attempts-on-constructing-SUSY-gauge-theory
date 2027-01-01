import OrderedIndex.Quarter
import LatticeCharacter.Raw

/-! The antiperiodic seam and the adjoint colour shifts preserve spin, for a stencil of arbitrary length. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.Sprint01
open LatticeCharacter
namespace OrderedIndex

variable {n : ℕ} [NeZero n]

theorem diff_entry (U : Config n) (μ : Fin 4) (i j : Slot n) (h : i.2.1 ≠ j.2.1) :
    wilsonDiff U μ i j = 0 := by
  simp [wilsonDiff, Matrix.star_apply, shift, h, Ne.symm h]

theorem stencil_entry (U : Config n) (ds : List (Fin 4)) (i j : Slot n) (h : i.2.1 ≠ j.2.1) :
    spinDiffs U ds i j = 0 := by
  induction ds generalizing i with
  | nil =>
    have e : i ≠ j := fun hij => h (congrArg (fun x : Slot n => x.2.1) hij)
    simp [spinDiffs, Matrix.one_apply, e]
  | cons μ ds ih =>
    change (wilsonDiff U μ * spinDiffs U ds) i j = 0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases e : i.2.1 = k.2.1
    · rw [ih k (e ▸ h), mul_zero]
    · rw [diff_entry U μ i k e, zero_mul]

omit [NeZero n] in
theorem quarter_letter (i : Slot n) :
    twist n Complex.I (FreeAlgebra.ι ℂ i) = spinPhase i.2.1 • FreeAlgebra.ι ℂ i := by
  rw [twist_letter, signAt, spinPhase]
  split <;> simp [Complex.inv_I]

theorem quarter_row (U : Config n) (ds : List (Fin 4)) (i : Slot n) :
    twist n Complex.I (LatticeGap.row (spinDiffs U ds i)) =
      spinPhase i.2.1 • LatticeGap.row (spinDiffs U ds i) := by
  rw [LatticeGap.row, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, quarter_letter]
  by_cases e : i.2.1 = j.2.1
  · rw [e, smul_comm]
  · rw [stencil_entry U ds i j e, zero_smul, zero_smul, smul_zero]

end OrderedIndex

#print axioms OrderedIndex.diff_entry
#print axioms OrderedIndex.stencil_entry
#print axioms OrderedIndex.quarter_letter
#print axioms OrderedIndex.quarter_row
