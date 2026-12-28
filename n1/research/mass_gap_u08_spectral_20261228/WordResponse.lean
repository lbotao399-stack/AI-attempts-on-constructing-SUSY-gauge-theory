import XuGap.SpectralBessel
import XuGap.CrossedEvaluation
import XuGap.LeftDeletion

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Undivided response to one original coordinate

The source is kept as a linear functional on the whole exterior
algebra. No vacuum coefficient is canceled, even on a singular stratum.
-/

variable {I : Type} [Fintype I] [DecidableEq I]

def response (W : Ket I) (l : List (Test I)) : Test I :=
  fun i => W (letters (unitRow i :: l))

theorem first_read (W : Ket I) (l : List (Test I)) (x : Test I) :
    W (letters (x :: l)) = x ⬝ᵥ response W l := by
  have h : response W l = probes W (parity (letters l)) := by
    funext i
    rw [response,letters_cons,Occupied.prepend]
    rfl
  rw [letters_cons,Occupied.prepend,probe_read,h]

theorem response_square (W : Ket I) (l : List (Test I)) :
    rowLength (response W l) ^ 2 =
      ∑ i, Complex.normSq (W (letters (unitRow i :: l))) := by
  rw [rowLength_sq]
  rfl

variable {n : ℕ} [NeZero n] {U : Config n} {β : ℝ} {S : Finset ℝ}

theorem measured_variation (ha : gaugeDensity β U ≠ 0) (S : Finset ℝ)
    (W : Ket (Slot n)) (x : Test (Slot n)) (l : List (Test (Slot n))) :
    ∑ s ∈ S, ‖W (letters ((x ᵥ* atom U s) :: l))‖ ≤ rowLength x * rowLength (response W l) := by
  simp only [first_read]
  exact spectral_variation ha S x _

theorem first_resolve (p : Resolves U S)
    (W : Ket (Slot n)) (x : Test (Slot n)) (l : List (Test (Slot n))) :
    ∑ s ∈ S, W (letters ((x ᵥ* atom U s) :: l)) = W (letters (x :: l)) := by
  have t := row_sum_metric S (fun s => x ᵥ* atom U s) (conjugated (response W l))
  rw [resolve_row p] at t
  simpa only [first_read,rowMetric,conjugated_twice] using t.symm

theorem measured_cap (ha : gaugeDensity β U ≠ 0)
    {w : ℝ → ℂ} {H : ℝ} (hH : 0 ≤ H) (hw : ∀ s ∈ S, ‖w s‖ ≤ H)
    (W : Ket (Slot n)) (x : Test (Slot n)) (l : List (Test (Slot n))) :
    ∑ s ∈ S, ‖w s * W (letters ((x ᵥ* atom U s) :: l))‖ ≤
      H * (rowLength x * rowLength (response W l)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (measured_variation ha S W x l) hH)
  rw [mul_sum]
  refine sum_le_sum fun s h => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hw s h) (norm_nonneg _)

#print axioms XuGap.OriginalMeasure.Occupied.first_read
#print axioms XuGap.OriginalMeasure.Occupied.response_square
#print axioms XuGap.OriginalMeasure.Occupied.measured_variation
#print axioms XuGap.OriginalMeasure.Occupied.first_resolve
#print axioms XuGap.OriginalMeasure.Occupied.measured_cap

end XuGap.OriginalMeasure.Occupied
