import SplitIndex.Slots

/-! Block diagonal algebra for the original blockShift on the child coordinate. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1MatrixSpectralU01
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open IndexTransport
open WilsonCompare XuGap.ActualU1BlockShiftU01
namespace SplitIndex

variable {P I : Type} [DecidableEq P]
variable (A B : P → Matrix I I ℂ)

theorem diag_add : diag A + diag B = diag (fun p => A p + B p) := by
  ext i j
  by_cases h : j.1 = i.1 <;> simp [diag,blockShift,h]

theorem diag_sub [Fintype P] [Fintype I] [DecidableEq I] : diag A - diag B = diag (fun p => A p - B p) :=
  blockShift_sub _ _ _

theorem diag_neg : -diag A = diag (fun p => -A p) := by
  ext i j
  by_cases h : j.1 = i.1 <;> simp [diag,blockShift,h]

theorem diag_star [Fintype P] [Fintype I] [DecidableEq I] : star (diag A) = diag (fun p => star (A p)) :=
  blockShift_star _ _

theorem diag_smul (c : ℂ) : c • diag A = diag (fun p => c • A p) := by
  ext i j
  by_cases h : j.1 = i.1 <;> simp [diag,blockShift,h]

theorem diag_sum {L : Type} (s : Finset L) (F : L → P → Matrix I I ℂ) :
    ∑ i ∈ s, diag (F i) = diag (fun p => ∑ i ∈ s, F i p) := by
  ext i j
  by_cases h : j.1 = i.1 <;> simp [diag,blockShift,h,Matrix.sum_apply]

variable [DecidableEq I]

theorem diag_one [Fintype P] [Fintype I] : diag (fun _ : P => (1 : Matrix I I ℂ)) = 1 := blockShift_one

theorem diag_mul [Fintype P] [Fintype I] :
    diag A * diag B = diag (fun p => A p * B p) :=
  blockShift_mul _ _ _ _

theorem diag_bound [Fintype P] [Fintype I] {r : ℝ} (h : 0 ≤ r)
    (p : ∀ j, ‖A j‖ ≤ r) : ‖diag A‖ ≤ r := blockShift_norm_le _ A _ h p

end SplitIndex

#print axioms SplitIndex.diag_add
#print axioms SplitIndex.diag_sub
#print axioms SplitIndex.diag_neg
#print axioms SplitIndex.diag_star
#print axioms SplitIndex.diag_smul
#print axioms SplitIndex.diag_sum
#print axioms SplitIndex.diag_one
#print axioms SplitIndex.diag_mul
#print axioms SplitIndex.diag_bound
