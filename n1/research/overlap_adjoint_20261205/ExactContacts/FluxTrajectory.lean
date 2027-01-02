import ExactContacts.FluxLimit
import ExactContacts.WindowWords

/-! # The original physical period on either boundary condition -/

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

theorem at_period (tr : Trajectory) (i : ℕ)
    (P : ℕ → Bool) (s : ∀ N, Finset (Site (tr.size i N))) (t : ℕ → ℝ)
    (p : ∀ᶠ N in atTop, 0 < t N)
    (e : Tendsto (fun N => ((s N).card:ℝ) / (tr.β i N * (t N)^2)) atTop (𝓝 0)) :
    Tendsto (fun N => (∫ A in rough (P N) (s N) (t N),
      Curvature.weight (P N) (tr.β i N) A ∂linkMeasure (tr.size i N)) /
        mass (P N) (tr.size i N) (tr.β i N)) atTop (𝓝 0) :=
  vanishing (tr.lattice i) P (tr.β i) t s (tendsto_atTop.2 (Fluctuation.trajectory_size tr i))
    ((running tr i).eventually_ge_atTop 1) (LinkVolume.coupling_window tr i) p e

end ExactContacts.FluxShift
