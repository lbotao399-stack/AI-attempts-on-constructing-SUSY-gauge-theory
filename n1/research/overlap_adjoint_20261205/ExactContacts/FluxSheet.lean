import ExactContacts.FluxWrap

/-! # The curl of the center correction is the difference of the two flux sheets -/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open MeasureTheory Filter Topology
open LatticeGap LatticeGap.Xi LatticeMove LatticeDag.Exchange
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.NativePTransitions947 XuGap.NativePTransitionCocycle947
open XuGap.NativePSU2947 XuGap.MagneticGrid
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open ExactContacts.Marked ExactContacts.Curvature
namespace ExactContacts.FluxShift

variable {n : ℕ} [NeZero n]

def sheet (d : Fin 4 → ℤ) (x : Site n) (i : Fin 4) : ℤ :=
  wind x i 0 * turns d x 1 - turns d x 0 * wind (shiftSite d x) i 1

def corner (x : Site n) (i j : Fin 4) : ℤ :=
  wind x i 0 * wind x j 1 - wind x j 0 * wind x i 1

theorem sheet_curl (d : Fin 4 → ℤ) (x : Site n) {i j : Fin 4} (h : i ≠ j) :
    sheet d x i + sheet d (advance x i) j - sheet d (advance x j) i - sheet d x j =
      corner x i j - corner (shiftSite d x) i j := by
  simp only [sheet,corner,step_shift,wind_other _ i j h,wind_other _ j i h.symm,turn_step]
  ring

theorem signed_sheet (d : Fin 4 → ℤ) (x : Site n) {i j : Fin 4} (h : i ≠ j) :
    (centralMinus ^ (sheet d x i + sheet d (advance x i) j - sheet d (advance x j) i -
      sheet d x j)) * crossing (wind (shiftSite d x) i) (wind (shiftSite d x) j) =
      crossing (wind x i) (wind x j) := by
  rw [sheet_curl d x h,crossing,crossing,← zpow_add]
  unfold corner
  rw [sub_add_cancel]

end ExactContacts.FluxShift
