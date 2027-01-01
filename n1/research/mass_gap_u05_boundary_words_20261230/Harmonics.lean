import BoundaryWords.Relate

/-! Even Chebyshev modes transform as the squared operator. The diagonal trace loses the unitary factor. -/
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
variable {a μ : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {e : Equiv.Perm (Site n)} {f : Site n → FiberM} {M N P' Q' : Op n}

omit [NeZero n] in
theorem relate_modes (u : Ortho f) (w : Relate e f (M^2) (N^2)) (k : ℕ) :
    Relate e f (harmonic M k) (harmonic N k) := by
  have b : Relate e f (reduced M) (reduced N) :=
    Relate.scale (Relate.sub ((Relate.one u).scale _) w) _
  induction k using Nat.twoStepInduction with
  | zero => exact Relate.one u
  | one => exact b
  | more k a c =>
    simp only [ThermalWords.harmonic]
    exact ((b.mul c u).scale _).sub a

omit [NeZero n] in
theorem relate_trace (u : Ortho f) (h : Relate e f M N) (x : Site n) :
    (siteBlock x x N).trace = (siteBlock (e x) (e x) M).trace := by
  rw [h,Matrix.trace_mul_cycle, (u x).1, one_mul]

theorem trace_mode (U : Config n) (k : ℕ) (x : Site n) :
    modeCell k x U = (siteBlock x x (harmonic (wilsonH U) k)).trace.re := by
  simp only [modeCell,Matrix.trace,Matrix.diag_apply,Complex.re_sum,siteBlock,
    LinearMap.coe_mk,AddHom.coe_mk]

theorem trace_invariance (u : Ortho f)
    (w : Relate e f (wilsonH U ^ 2) (wilsonH V ^ 2)) (k : ℕ) (x : Site n) :
    modeCell k x V = modeCell k (e x) U := by
  rw [trace_mode,trace_mode,relate_trace u (relate_modes u w k)]

#print axioms BoundaryWords.relate_modes
#print axioms BoundaryWords.relate_trace
#print axioms BoundaryWords.trace_mode
#print axioms BoundaryWords.trace_invariance

end BoundaryWords
end
