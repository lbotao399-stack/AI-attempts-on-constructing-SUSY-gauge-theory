import TwistedVacuum.ComplexGauge

/-! Antisymmetry under exchange cancels the integrated imaginary part exactly. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm

open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}
variable [NeZero n]

theorem integral_cancel {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [SecondCountableTopology X]
    {K : X → X → ℝ} (hc : Continuous (Function.uncurry K))
    (h : ∀ x y, K y x = -K x y) : total μ K = 0 := by
  have eq : total μ K = -total μ K := by
    unfold total row
    conv_lhs =>
      rw [integral_integral_swap (compact_integral hc)]
      arg 2
      ext x
      arg 2
      ext y
      rw [h x y]
    simp_rw [integral_neg]
  linarith

theorem density_swap (hn : EvenBox n) {β : ℝ} (hb : 0 ≤ β) (a : Fin 4)
    (S : Axes) (U V : Config n) :
    density β S (paste a V U) = density β S (paste a U V) := by
  rw [factor hn,factor hn,exit,exit,(reflection hb a S).symm_exit,
      mul_comm (bulk β a S V)]

theorem imaginary_zero (hn : EvenBox n) {β u : ℝ} (hb : 0 ≤ β) (hu : 0 ≤ u)
    (m : ℝ) (S : Axes) :
    gauged β S (fun U : Config n => (zWeight u m S U).im) = 0 := by
  rw [← paste_total hn β 0 (im_observable u m S)]
  haveI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  apply integral_cancel
  · exact ((density_cont β S).mul (im_observable u m S).1).comp (paste_cont 0)
  intro x y
  rw [density_swap hn hb,← pasted_swap hn 0 hu,Complex.conj_im,mul_neg]

#print axioms TwistedVacuum.integral_cancel
#print axioms TwistedVacuum.density_swap
#print axioms TwistedVacuum.imaginary_zero

end TwistedVacuum
end
