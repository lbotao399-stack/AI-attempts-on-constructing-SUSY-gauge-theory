import ExactContacts.FluxRadius
import ExactContacts.Pair

/-! # A single ordered row tests the signal and all separated upper bounds -/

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

open MagneticVacuum
variable {P : Programme} (X : Auxiliary P)

theorem fixed_signal :
    Signal X ↔ ∃ r : ℝ, 0 < r ∧ ∃ b : ℝ, 0 < b ∧ Rectangles fun i N =>
      b * (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re ≤
        (X.Z i N * P.tr.a N)^2 * ((X.size N:ℝ)^4 *
          ∑ z : Site (X.size N), if r ≤ radius 0 z then Marked.edge (P.tr.β i N) 0 z else 0) := by
  rw [signal_iff_tail]
  have h (N : ℕ) : Even (X.size N) := (X.lattice N).even
  simp only [TailMargin,fixed_tail (h _)]

theorem fixed_bound :
    (∀ f g : GoT.Test, SepP X.d [f,g] → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      ‖X.pair i N f g‖ ≤ C) ↔
    ∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      (X.Z i N * P.tr.a N)^2 * ((X.size N:ℝ)^4 *
        ∑ z : Site (X.size N), if r ≤ radius 0 z then Marked.edge (P.tr.β i N) 0 z else 0) ≤
        C * (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re := by
  rw [pairs_iff_tail]
  have h (N : ℕ) : Even (X.size N) := (X.lattice N).even
  simp only [TailBound,fixed_tail (h _)]

end ExactContacts.FluxShift
