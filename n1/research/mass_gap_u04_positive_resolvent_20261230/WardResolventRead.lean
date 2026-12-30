import XuGap.WardResolventContinuous

/-!
# Reading the trace on the original product of link groups

Only the density-free observable needs a choice of representative
off the gauge support. On the support it uses the physical kernel.
-/

noncomputable section
open MeasureTheory
open XuGap.WardGram
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01
namespace XuGap.WardResolvent

variable {n : ℕ} [NeZero n] (m : ℝ) (j : ℕ) (t : ℝ)

def reading (U : Config n) :=
  penalty (orderedMatrix (majoranaExtension U m)) j t

theorem reading_nn (ht : 0 < t) (U : Config n) :
    0 ≤ reading m j t U := penalty_nonneg _ _ _ ht

theorem reading_cont (ht : 0 < t) :
    Continuous (reading (n := n) m j t) := by
  apply penalty_continuous _ ht
  apply continuous_matrix
  intro i k
  change Continuous fun U : Config n =>
    majoranaExtension U m ((slotOrder n).symm i) ((slotOrder n).symm k)
  exact (continuous_apply _).comp ((continuous_apply _).comp (majoranaExtension_continuous m))

theorem reading_eq (β : ℝ) (U : Config n) (hU : gaugeDensity β U ≠ 0) :
    reading m j t U = penalty (kernel U m) j t := by
  rw [reading,majoranaExtension_eq_actual β m U (actual_slack_admitted β U hU)]
  rfl

theorem reading_one (β : ℝ) (U : Config n) (hU : gaugeDensity β U ≠ 0) (ht : 0 < t) :
    reading m 1 t U = t^2 * ((smooth (kernel U m) 1 t)⁻¹).trace.re / 4 := by
  rw [reading_eq _ _ _ β U hU,first_count,count_trace _ 1 t ht,mul_one]

#print axioms XuGap.WardResolvent.reading
#print axioms XuGap.WardResolvent.reading_nn
#print axioms XuGap.WardResolvent.reading_cont
#print axioms XuGap.WardResolvent.reading_eq
#print axioms XuGap.WardResolvent.reading_one

end XuGap.WardResolvent
