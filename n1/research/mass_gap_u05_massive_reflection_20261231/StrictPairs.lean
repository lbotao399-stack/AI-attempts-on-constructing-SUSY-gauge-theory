import MassBridge.Clock

/-! The original separated packets are ordered joins before any heat calculation. -/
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
variable {M : ℕ → ℝ} {K : Label → ℕ} {V : Label} {b j : ℕ}

theorem joined_packets (p : NumberData D z) (hd : 0 < δ)
    (hw : ∀ j, Strict tr i μ δ D.G (W j)) :
    ∀ᶠ N in atTop, Joined (μ-1) (fun j => fieldProduct D i N μ (W j)) (packets D i N μ W) := by
  have f := eventually_all.mpr fun x => eventually_all.mpr fun y =>
    order_packet D hd (hw x) (hw y)
  filter_upwards [f,boxes tr i,p.valid hw] with N e hn h x y U
  exact (e x y U).trans (by rw [joined_link hn hd (hw x) (W y) (h x)]; rfl)

def signAt (D : Notes tr) (i : ℕ) (μ : Fin 4) (W : Fin k → Word) (c : Fin k → ℂ)
    (l N : ℕ) :=
  signedMass (μ-1) (tr.β i N) (heatTime tr l N) (tr.m i N) (depthFor (heatTime tr l N))
    (packets D i N μ W) c

theorem sign_probe (f : Floor tr i) (D : Notes tr) (μ : Fin 4)
    (W : Fin k → Word) (c : Fin k → ℂ) :
    ∀ᶠ N in atTop, ∀ l, LinearProbe (signAt D i μ W c l N) := by
  filter_upwards [f.band] with N e l
  exact signed_probe (tr.lattice i N).even e.1.le e.2.le
    (fun x y => packet_good D i N μ (W x) (W y)) (μ-1) (tr.β i N)
    (heatTime tr l N) (depthFor (heatTime tr l N)) c

#print axioms MassBridge.joined_packets
#print axioms MassBridge.signAt
#print axioms MassBridge.sign_probe

end MassBridge
end
