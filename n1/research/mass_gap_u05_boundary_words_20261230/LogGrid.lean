import BoundaryWords.LogTime

/-! One logarithmic heat schedule resolves the vacuum and an entire finite matrix at the same time. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {r m η : ℝ}

variable {M : ℕ → ℝ} {K : Label → ℕ} {b l : ℕ}

theorem log_grid (q : Reference tr i M) (h : Powers D i M K)
    (μ : Fin 4) (W : Fin k → Word) (hr : 0 < r) :
    ∀ᶠ l in atTop, ∀ᶠ N in atTop, SeaGrid D i N μ W r
      (M N) (heatTime tr l N) (depthFor (heatTime tr l N)) := by
  have a : ∀ᶠ l in atTop, ∀ x y, ∀ᶠ N in atTop,
      referenceTime (tr.β i N) (M N) (r*‖denominatorA tr i N‖)
        (packet D i N μ (W x) (W y)) ≤ heatTime tr l N :=
    eventually_all.mpr fun x => eventually_all.mpr fun y =>
      log_time q (packet_cost q h μ (W x) (W y)) hr
  filter_upwards [a,log_time q (one_cost q) hr] with l p t
  filter_upwards [q.mass,t,eventually_all.mpr (fun x => eventually_all.mpr (p x))] with N m e s
  exact ⟨m.1,m.2,(depth_spec _).1,(depth_spec _).2,e,s⟩

#print axioms BoundaryWords.log_grid

end BoundaryWords
end
