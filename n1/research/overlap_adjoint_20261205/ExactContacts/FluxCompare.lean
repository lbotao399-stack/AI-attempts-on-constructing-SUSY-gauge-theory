import ExactContacts.FluxUniform
import ExactContacts.Outside

/-! # A single exclusion in the original source and its divisor -/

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

variable {Q : Programme} (X : Auxiliary Q)

theorem comparison_at (S : ∀ _i N, Set (Config (X.size N))) {i N : ℕ} {r : ℝ}
    (m : MeasurableSet (S i N))
    (a : (∫ A in S i N, Curvature.weight true (Q.tr.β i N) A ∂linkMeasure (X.size N)) ≤
      mass true (X.size N) (Q.tr.β i N) / 2)
    (q : ∀ R, R ≤ r → (∫ A in S i N, Marked.spreadDensity (Q.tr.β i N) R A
      ∂linkMeasure (X.size N)) ≤ spread (X.size N) (Q.tr.β i N) R / 2) :
    Comparison X S r i N := by
  have v := retained_vacuum (X.lattice N) (Q.tr.β i N) (S i N) m a
  refine ⟨v.1,v.2,fun R => ⟨?_,?_⟩⟩
  · exact setIntegral_le_integral (spread_integrable (X.lattice N) _ _)
      (.of_forall (spread_nonneg (X.lattice N) _ _))
  refine (spread_mono (X.lattice N) _ (min_le_right r R)).trans ?_
  have b := q _ (min_le_left r R)
  have k := integral_add_compl m (spread_integrable (X.lattice N) (Q.tr.β i N) (min r R))
  unfold Marked.retained
  unfold spread at b ⊢
  linarith! only [b,k]

theorem preserved_of_comparison (S : ∀ _i N, Set (Config (X.size N))) {r : ℝ}
    (p : 0 < r) (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop, Comparison X S r i N) :
    Preserved X S := by
  refine ⟨?_,signal_retained X S p h,pairs_retained X S p h⟩
  filter_upwards [h] with i a
  filter_upwards [a] with N z
  linarith only [z.2.1,MagneticVacuum.original_pos X i N]

end ExactContacts.FluxShift
