import MassBridge.ScaledSupport

/-! On each half multiply every active source by sqrt(1-m) before ordering. Then the doubled heat reading uses the original ordered product. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate ComplexOrder
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords ThermalWords BoundaryWords
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {U : Config n}
variable {β u m s r t η : ℝ} {a : Fin 4} {d : ℕ}
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
open LatticeMove
open XuGap.ActualU2SpinReality XuGap.ActualU1AdmittedPolarityU01
variable {c : ℂ} {X Y : Obs n}

theorem join_stretch (a : Fin 4) (r : ℝ) (P Q : Config n → Obs n) (U : Config n) :
    joined a (stretch r P) (stretch r Q) U =
      rescale n r (joined a P Q U) := by
  simp only [joined,stretch,mirror_scale,map_mul]

theorem restore_order (he : Even n) (hm : m < 1) (X : Obs n) (U : Config n) (u : ℝ) :
    readAt false (rescale n (root m) X) U u m =
      berezinOf (charge * withMass (smooth U u) m) (order X) * (scalar U u:ℂ) := by
  rw [readAt,active_exact (actual_wilson_hermitian U) (wilson_H_J_bilinear U) he u hm,
    inverse_scale (root_ne hm)]
  rfl

theorem join_restore {Y' : Config n → Obs n} (he : Even n) (hm : m < 1) (h : P U = order (joined a Q Y' U))
    (u : ℝ) :
    readAt false (joined a (stretch (root m) Q) (stretch (root m) Y') U) U u m =
      softValue P u m U * (scalar U u:ℂ) := by
  rw [root,join_stretch]
  exact (restore_order he hm (joined a Q Y' U) U u).trans (by
    rw [softValue,ThermalWords.Tested,h])

#print axioms MassBridge.join_stretch
#print axioms MassBridge.restore_order
#print axioms MassBridge.join_restore

end MassBridge
end
