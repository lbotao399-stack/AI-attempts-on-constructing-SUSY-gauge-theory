import MassBridge.MassDeficit

/-! Massive reflected products on the link plane need just the one-sided estimate at logarithmic times. -/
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

def placed (D : Notes tr) (i N : ℕ) (μ : Fin 4) (W : Fin k → Word) :=
  sharpForm (tr.β i N) (tr.m i N) (packets D i N μ W)

theorem placed_form (f : Floor tr i) (p : NumberData D z) (s : ScalarPowers tr z i)
    (hd : 0 < δ) (hw : ∀ j, Strict tr i μ δ D.G (W j))
    (e : FaceEstimate D i μ W) (c : Fin k → ℂ) (hr : 0 < r) (r1 : r ≤ 1) :
    ∀ᶠ N in atTop, CloseForm (placed D i N μ W) c ((price c+2)*r) := by
  obtain ⟨K,H⟩ := active_powers f.window p s
  obtain ⟨l,x,q⟩ := ((e.upper f c hr).and_eventually
    (packet_times f.window H μ W hr)).exists
  filter_upwards [x,q,f.band,boxes tr i,time_nonneg tr,joined_packets p hd hw,
    eventually_all.mpr fun y => physical_fine D hd (hw y)] with N a b m hn hu j h
  exact sharp_form hn h j (fun x y => packet_good D i N μ (W x) (W y)) m.1 m.2
    (tr.β_nonneg i N) (hu l) (depth_spec _).2 hr r1 b.1 b.2 c a

#print axioms MassBridge.placed
#print axioms MassBridge.placed_form

end MassBridge
end
