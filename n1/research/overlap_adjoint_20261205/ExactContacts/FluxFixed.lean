import ExactContacts.FluxPreserve

/-! # All fixed local tolerances preserve the detection and upper tests -/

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

theorem fixed_windows {Q : Programme} (X : Auxiliary Q)
    (s : ∀ _i N : ℕ, Finset (Site (X.size N))) (t : ℕ → ℝ)
    (h : ∀ᶠ i in atTop, 0 < t i ∧ ∃ K : ℕ, ∀ᶠ N in atTop, (s i N).card ≤ K) :
    Preserved X (fun i N => rough true (s i N) (t i)) := by
  obtain ⟨δ,p,a⟩ := preserved_windows
  apply a X s (fun i _ => t i)
  filter_upwards [h] with i d
  obtain ⟨e,K,r⟩ := d
  have u := bounded_window _ (running Q.tr i) (fun N => (s i N).card) r e
  exact (u.eventually_le_const p).mono fun _ v => ⟨e,v⟩

end ExactContacts.FluxShift
