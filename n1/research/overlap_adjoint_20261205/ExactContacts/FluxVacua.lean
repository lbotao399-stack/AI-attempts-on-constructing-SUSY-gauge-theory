import ExactContacts.FluxLimit

/-! # One window test on the auxiliary geometry, for both original measures -/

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

variable {Q : Programme} (X : Auxiliary Q) (i : ℕ)

theorem cutoff (P : ℕ → Bool) (s : ∀ N, Finset (Site (X.size N))) (t : ℕ → ℝ)
    (p : ∀ᶠ N in atTop, 0 < t N)
    (e : Tendsto (fun N => ((s N).card:ℝ) / (Q.tr.β i N * (t N)^2)) atTop (𝓝 0)) :
    Tendsto (fun N => (∫ A in rough (P N) (s N) (t N),
      Curvature.weight (P N) (Q.tr.β i N) A ∂linkMeasure (X.size N)) /
        mass (P N) (X.size N) (Q.tr.β i N)) atTop (𝓝 0) :=
  vanishing X.lattice P (Q.tr.β i) t s (size_tends X)
    ((running Q.tr i).eventually_ge_atTop 1) (running_ceiling X i) p e

theorem finite_window (P : ℕ → Bool) (s : ∀ N, Finset (Site (X.size N)))
    {K : ℕ} (r : ∀ᶠ N in atTop, (s N).card ≤ K) {t : ℝ} (p : 0 < t) :
    Tendsto (fun N => (∫ A in rough (P N) (s N) t,
      Curvature.weight (P N) (Q.tr.β i N) A ∂linkMeasure (X.size N)) /
        mass (P N) (X.size N) (Q.tr.β i N)) atTop (𝓝 0) :=
  cutoff X i P s (fun _ => t) (.of_forall fun _ => p)
    (bounded_window _ (running Q.tr i) (fun N => (s N).card) r p)

end ExactContacts.FluxShift
