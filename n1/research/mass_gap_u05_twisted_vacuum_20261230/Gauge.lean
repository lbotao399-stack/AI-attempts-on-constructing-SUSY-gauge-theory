import TwistedVacuum.Continuous

/-! The magnetic partition bound for the gauge factor, without a fermion hypothesis. -/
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
variable {n : ℕ} [NeZero n]
variable {a μ ν : Fin 4} {x : Site n}


def partition (n : ℕ) [NeZero n] (β : ℝ) (S : Axes) : ℝ :=
  ∫ U, density β S U ∂linkMeasure n

theorem erase_axis (hn : EvenBox n) {β : ℝ} (hb : 0 ≤ β) (a : Fin 4) (S : Axes) :
    |partition n β S| ≤ partition n β (S.erase a) := by
  haveI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  have ht := halves_integral hn a S (density_cont β S) (density_change β S)
  have hc := halves_integral hn a (S.erase a) (density_cont β _) (density_change β _)
  unfold partition
  rw [← ht, ← hc]
  simp_rw [factor_identity hn β a S,factor hn β a S]
  exact (reflection hb a S).bound (board a) (bulk β a S) (cut_cont hn _ _ _) (exit_cont hn _ _ _)

theorem erase_all (hn : EvenBox n) {β : ℝ} (hb : 0 ≤ β) (S : Axes) :
    partition n β S ≤ partition n β ∅ := by
  induction S using Finset.induction_on with
  | empty => exact le_rfl
  | @insert a S h ih =>
    have ht := erase_axis hn hb a (insert a S)
    rw [Finset.erase_insert h] at ht
    exact ((le_abs_self _).trans ht).trans ih

theorem gauge_bound (hn : EvenBox n) {β : ℝ} (hb : 0 ≤ β) :
    |∫ U, Magnetic.gaugeDensity β U ∂linkMeasure n| ≤ ∫ U, gaugeDensity β U ∂linkMeasure n := by
  have h := (erase_axis hn hb 0 Finset.univ).trans (erase_all hn hb _)
  simpa only [partition,magnetic_density,original_density] using h

#print axioms TwistedVacuum.partition
#print axioms TwistedVacuum.erase_axis
#print axioms TwistedVacuum.erase_all
#print axioms TwistedVacuum.gauge_bound

end TwistedVacuum
end
