import BoundaryWords.ClockCost

/-! Every sufficiently large constant multiple of log inverse spacing eventually resolves a fixed packet. -/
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
variable {A : ∀ N, Config (tr.size i N) → Obs (tr.size i N)}

def heatTime (tr : Trajectory) (l N : ℕ) := (l:ℝ) * Real.log (scale tr N)

def depthFor (u : ℝ) := ⌈16*u⌉₊ + 1

theorem depth_spec (u : ℝ) : 1 ≤ depthFor u ∧ deep u (depthFor u) := by
  refine ⟨Nat.le_add_left _ _,?_⟩
  rw [deep,depthFor,Nat.cast_add,Nat.cast_one]
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)

theorem log_time (q : Reference tr i M) (h : Grows tr (relCost tr i M A))
    (hr : 0 < r) : ∀ᶠ l in atTop, ∀ᶠ N in atTop,
      referenceTime (tr.β i N) (M N) (r*‖denominatorA tr i N‖) (A N) ≤ heatTime tr l N := by
  obtain ⟨b,g⟩ := time_cost q h r
  filter_upwards [eventually_ge_atTop b] with l e
  filter_upwards [g,q.mass,scale_ge tr 1] with N a m y
  rw [heatTime,← Real.log_pow,referenceTime]
  have t := requirement_nn m.1 (mul_pos hr (norm_pos_iff.mpr (denominatorA_nz tr i N)))
    (A N) (tr.β i N)
  exact Real.log_le_log (by positivity) (((le_abs_self _).trans a).trans (pow_le_pow_right₀ y e))

#print axioms BoundaryWords.heatTime
#print axioms BoundaryWords.depthFor
#print axioms BoundaryWords.depth_spec
#print axioms BoundaryWords.log_time

end BoundaryWords
end
