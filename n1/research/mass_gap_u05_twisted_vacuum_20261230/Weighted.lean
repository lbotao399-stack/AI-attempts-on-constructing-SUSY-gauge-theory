import TwistedVacuum.Lift
import TwistedVacuum.Gauge

/-! An actual integral bound for any jointly positive pair of half-readings. -/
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


theorem weighted_test (hn : EvenBox n) {β : ℝ} (hb : 0 ≤ β) (a : Fin 4) (S : Axes)
    {F G : Config n → Config n → ℝ} (ht : Tested (doubled F G)) :
    Tested (doubled (fun x y => density β (S.erase a) (paste a x y) * F x y)
      (fun x y => density β S (paste a x y) * G x y)) := by
  simp_rw [factor_identity hn β a S,factor hn β a S]
  exact shared_cut (reflection hb a S) (across_positive hb a) (board a) (bulk β a S) ht

def GaugeObservable (S : Axes) (W : Config n → ℝ) : Prop :=
  Continuous W ∧ ∀ g U, W (gauge S g U) = W U

def gauged (β : ℝ) (S : Axes) (W : Config n → ℝ) : ℝ :=
  ∫ U, density β S U * W U ∂linkMeasure n

theorem paste_total (hn : EvenBox n) (β : ℝ) (a : Fin 4) {S : Axes} {W : Config n → ℝ}
    (h : GaugeObservable S W) :
    total (linkMeasure n) (fun x y => density β S (paste a x y) * W (paste a x y)) =
      gauged β S W := by
  exact halves_integral hn a S ((density_cont β S).mul h.1) (by
    intro g U
    rw [density_change,h.2 g U])

theorem weighted_bound (hn : EvenBox n) {β : ℝ} (hb : 0 ≤ β) (a : Fin 4) (S : Axes)
    {W V : Config n → ℝ} (hw : GaugeObservable (S.erase a) W) (hv : GaugeObservable S V)
    (ht : Tested (doubled (fun x y => W (paste a x y)) (fun x y => V (paste a x y)))) :
    |gauged β S V| ≤ gauged β (S.erase a) W := by
  haveI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  rw [← paste_total hn β a hv,← paste_total hn β a hw]
  exact doubled_bound (weighted_test hn hb a S ht)
    (((density_cont β (S.erase a)).mul hw.1).comp (paste_cont a))
    (((density_cont β S).mul hv.1).comp (paste_cont a))

#print axioms TwistedVacuum.weighted_test
#print axioms TwistedVacuum.GaugeObservable
#print axioms TwistedVacuum.gauged
#print axioms TwistedVacuum.paste_total
#print axioms TwistedVacuum.weighted_bound

end TwistedVacuum
end
