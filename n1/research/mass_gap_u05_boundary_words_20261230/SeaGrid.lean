import BoundaryWords.RelativeResolution
import BoundaryWords.Upper

/-! A common heat time and polynomial degree. The auxiliary mass can be selected before the cutoff-dependent packet and vacuum tests. -/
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

def SeaGrid (D : Notes tr) (i N : ℕ) (μ : Fin 4) (W : Fin k → Word)
    (r m u : ℝ) (d : ℕ) : Prop :=
  0 < m ∧ m ≤ 1 ∧ 1 ≤ d ∧ deep u d ∧
    referenceTime (tr.β i N) m (r*‖denominatorA tr i N‖)
      (1 : Config (tr.size i N) → Obs (tr.size i N)) ≤ u ∧
    ∀ x y, referenceTime (tr.β i N) m (r*‖denominatorA tr i N‖)
      (packet D i N μ (W x) (W y)) ≤ u

theorem sea_grid (D : Notes tr) (i N : ℕ) (μ : Fin 4) (W : Fin k → Word)
    (r : ℝ) (p : 0 < m) (b : m ≤ 1) :
    ∀ᶠ u in atTop, ∀ᶠ d in atTop, SeaGrid D i N μ W r m u d := by
  let T (x y : Fin k) := referenceTime (tr.β i N) m (r*‖denominatorA tr i N‖)
    (packet D i N μ (W x) (W y))
  have q : ∀ᶠ u in atTop, ∀ x y, T x y ≤ u :=
    eventually_all.mpr fun x => eventually_all.mpr fun y => eventually_ge_atTop (T x y)
  filter_upwards [q,eventually_ge_atTop (referenceTime (tr.β i N) m
    (r*‖denominatorA tr i N‖) (1 : Config (tr.size i N) → Obs (tr.size i N)))] with u a g
  filter_upwards [enough_degree u] with d c
  exact ⟨p,b,c.1,c.2,g,a⟩

theorem SeaGrid.nonneg (h : SeaGrid D i N μ W r m u d) (hr : 0 < r) : 0 ≤ u :=
  (time_nn h.1 (mul_pos hr (norm_pos_iff.mpr (denominatorA_nz tr i N))) _ _).trans
    h.2.2.2.2.1

theorem sea_near (hn : EvenBox n) (g : P ∈ Good n) (p : 0 < m) (b : m ≤ 1)
    (hd : deep u d) (e : 0 < η) (hu : referenceTime β m η P ≤ u) :
    ‖nearRead β β u d P - linkRead β (sharpValue P 0)‖ ≤ η := by
  obtain ⟨a,t,q⟩ := reference_ready p e hu
  exact (point_cost hn g p b a hd t _ _).trans q

#print axioms BoundaryWords.SeaGrid
#print axioms BoundaryWords.sea_grid
#print axioms BoundaryWords.SeaGrid.nonneg
#print axioms BoundaryWords.sea_near

end BoundaryWords
end
