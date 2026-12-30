import TwistedVacuum.Weighted
import TwistedVacuum.SignedFlow
import TwistedVacuum.Color

/-! Actual four-axis comparison from a finite-dimensional paired representation. -/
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
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm


def PairedAt (a : Fin 4) (W V : Config n → ℝ) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq I) (_ : Nonempty I)
    (A : Config n → Mat I) (D : J → Config n → Mat I) (U L : Config n → Mat I)
    (i : I) (k : J → Bool) (c : J → Fin 3),
    (∀ x y, W (paste a x y) = amplitude A D U L i x y) ∧
    (∀ x y, V (paste a x y) = twisted A D U L i (fun j => thermalSign a (k j) (c j)) x y)

theorem paired_positive (a : Fin 4) {W V : Config n → ℝ} (p : PairedAt a W V) :
    Tested (doubled (fun x y => W (paste a x y)) (fun x y => V (paste a x y))) := by
  obtain ⟨I,J,_,_,_,_,A,D,U,L,i,k,c,hw,hv⟩ := p
  simp_rw [hw,hv]
  exact signed_tested A D U L i _ (fun j => thermal_unit a (k j) (c j))

structure Auxiliary (W : Axes → Config n → ℝ) : Prop where
  obs : ∀ S, GaugeObservable S (W S)
  pair : ∀ S : Axes, ∀ a ∈ S, PairedAt a (W (S.erase a)) (W S)

theorem step_bound (hn : EvenBox n) {β : ℝ} (hb : 0 ≤ β)
    {W : Axes → Config n → ℝ} (h : Auxiliary W) (S : Axes) {a : Fin 4} (ha : a ∈ S) :
    |gauged β S (W S)| ≤ gauged β (S.erase a) (W (S.erase a)) :=
  weighted_bound hn hb a S (h.obs _) (h.obs _) (paired_positive a (h.pair S a ha))

theorem partial_bound (hn : EvenBox n) {β : ℝ} (hb : 0 ≤ β)
    {W : Axes → Config n → ℝ} (h : Auxiliary W) (S : Axes) :
    gauged β S (W S) ≤ gauged β ∅ (W ∅) := by
  induction S using Finset.induction_on with
  | empty => exact le_rfl
  | @insert a S ha ih =>
    have ht := step_bound hn hb h (insert a S) (Finset.mem_insert_self a S)
    rw [Finset.erase_insert ha] at ht
    exact ((le_abs_self _).trans ht).trans ih

theorem auxiliary_bound (hn : EvenBox n) {β : ℝ} (hb : 0 ≤ β)
    {W : Axes → Config n → ℝ} (h : Auxiliary W) :
    |∫ U, Magnetic.gaugeDensity β U * W Finset.univ U ∂linkMeasure n| ≤
      ∫ U, gaugeDensity β U * W ∅ U ∂linkMeasure n := by
  have e := (step_bound hn hb h Finset.univ (Finset.mem_univ 0)).trans (partial_bound hn hb h _)
  simpa only [gauged,magnetic_density,original_density] using e

#print axioms TwistedVacuum.PairedAt
#print axioms TwistedVacuum.paired_positive
#print axioms TwistedVacuum.Auxiliary
#print axioms TwistedVacuum.step_bound
#print axioms TwistedVacuum.partial_bound
#print axioms TwistedVacuum.auxiliary_bound

end TwistedVacuum
end
