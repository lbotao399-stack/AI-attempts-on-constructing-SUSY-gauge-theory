import SeaDisk.MasslessTest
import XuGap.ActualU2DenominatorBridge

/-! The Taylor density is continuous on all links. Full Haar support promotes a single nonzero contribution to a nonzero ensemble coefficient. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open BoundaryWords ThermalWords PairedWords TwistedVacuum
variable {n : ℕ} [NeZero n] {i j : ℕ} {T R : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {k l r : ℕ}
open Polynomial Finset
variable {U : Config n} {z : ℂ} {β : ℝ}
open MeasureTheory XuGap.OriginalMeasure
open scoped ComplexOrder
variable {tr : Trajectory} {a m t u v : ℝ} {d b N : ℕ} {M : ℕ → ℝ}

theorem full_links (n : ℕ) [NeZero n] : Measure.IsOpenPosMeasure (linkMeasure n) := by
  have a : Measure.IsOpenPosMeasure (gaugeHaar : Measure SU2) :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ:=gaugeHaar) Set.univ isCompact_univ
      (by rw [XuGap.ActualSU2HaarU01.haar_univ]; norm_num)
  letI : ∀ _ : Link n, Measure.IsOpenPosMeasure gaugeHaar := fun _ => a
  unfold linkMeasure
  exact Measure.pi.isOpenPosMeasure _

theorem order_continuous (n : ℕ) [NeZero n] (β : ℝ) (j : ℕ) :
    Continuous (fun U : Config n => globalWeight β U j) :=
  LatticeDag.Compact.berezin_continuous β 0 (contracted n j)

theorem order_zero (he : Even n) {β : ℝ} (e : denominator (n:=n) β 0 ≠ 0) (j : ℕ) :
    globalMoment n β j = 0 ↔ ∀ U : Config n, globalWeight β U j = 0 := by
  letI := full_links n
  rw [order_ae he e]
  constructor
  · intro g
    have z : (fun U : Config n => globalWeight β U j) = fun _ => 0 :=
      Measure.eq_of_ae_eq g (order_continuous n β j) continuous_const
    exact congrFun z
  · exact fun g => Eventually.of_forall g

theorem single_rank (he : Even n) {β : ℝ} (e : denominator (n:=n) β 0 ≠ 0) :
    globalMoment n β 1 ≠ 0 ↔ ∃ U : Config n, gaugeDensity β U ≠ 0 ∧ nullCount U = 2 := by
  simp only [ne_eq,order_zero he e,not_forall,← one_support he]

#print axioms SeaDisk.full_links
#print axioms SeaDisk.order_continuous
#print axioms SeaDisk.order_zero
#print axioms SeaDisk.single_rank

end SeaDisk
end
