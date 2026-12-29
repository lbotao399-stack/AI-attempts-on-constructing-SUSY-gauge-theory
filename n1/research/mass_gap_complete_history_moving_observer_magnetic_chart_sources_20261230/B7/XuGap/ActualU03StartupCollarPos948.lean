import XuGap.ActualU1GaugeContinuityU01
import XuGap.ActualU03StartupGaugeDensity948
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Literal nonvanishing of the Startup normalizing scalar on every
real bare beta: actual U01 compact normalized Haar collar at identity.
No interacting vacuum positivity or new normalization premise. -/
noncomputable section
namespace XuGap.ActualU03StartupCollarPos948
open MeasureTheory Set
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1GaugeContinuityU01
open XuGap.ActualU03StartupGaugeDensity948

theorem cutoff_nonnegative (u:Mat2):0≤cutoffBump u:=by
  unfold cutoffBump
  split_ifs
  · exact Real.exp_nonneg _
  · exact le_rfl

theorem literal_bump_one : cutoffBump (1:Mat2)=Real.exp (-1):=by
  have ht:traceReal (1:Mat2)=2:=by
    simp [traceReal,Matrix.trace,Fin.sum_univ_two]
  unfold cutoffBump
  rw [ht]
  norm_num

theorem literal_collar_one_positive : 0<collar (1:Mat2):=by
  let f:SU2→ℝ:=fun v=>cutoffBump (fundamental v)*cutoffBump (fundamental v)
  have hC:Continuous f:=
    (cutoffBump_continuous.comp fundamental_continuous).mul
      (cutoffBump_continuous.comp fundamental_continuous)
  have hI:Integrable f gaugeHaar:=
    integrableOn_univ.mp (hC.continuousOn.integrableOn_compact isCompact_univ)
  have hN:0≤f:=fun v=>mul_nonneg (cutoff_nonnegative _) (cutoff_nonnegative _)
  have hOne:fundamental (1:SU2)=1:=rfl
  have hP:f (1:SU2)≠0:=by
    change cutoffBump (fundamental (1:SU2))*cutoffBump (fundamental (1:SU2))≠0
    rw [hOne,literal_bump_one]
    exact mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _)
  have hOpen:Measure.IsOpenPosMeasure gaugeHaar:=by
    change Measure.IsOpenPosMeasure (Measure.haarMeasure XuGap.ActualSU2HaarU01.wholeSU2)
    infer_instance
  letI : Measure.IsOpenPosMeasure gaugeHaar:=hOpen
  have h:=integral_pos_of_integrable_nonneg_nonzero hC hI hN hP
  simpa [collar,f] using h

theorem literal_startup_scalar_positive (β:ℝ):0<startupScalar β:=
  mul_pos (Real.exp_pos β) literal_collar_one_positive

theorem literal_startup_gauge_unconditional {n:ℕ}[NeZero n](β:ℝ)(U:Config n):
    gaugeDensity β U=(startupScalar β)^(6*n^4)*startupGauge β U:=
  literal_startup_gauge β U (literal_startup_scalar_positive β).ne'

end XuGap.ActualU03StartupCollarPos948
end
#print axioms XuGap.ActualU03StartupCollarPos948.literal_bump_one
#print axioms XuGap.ActualU03StartupCollarPos948.literal_collar_one_positive
#print axioms XuGap.ActualU03StartupCollarPos948.literal_startup_gauge_unconditional
