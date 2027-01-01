import ActualOldStartupMarkedEKOwner432
import XuGap.WardCollar
import XuGap.ActualU03StartupCollarPos948

/-! The true original fixed physical rotor differentiability and
the actual protected nonzero collar. These discharge the
specific force-carrier receipts without differentiating any
Borel repair/flag decision. No uniform admissibility of a
flagged input is claimed. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open XuGap.ActualU03StartupCollarPos948 XuGap.ActualNativeCollarCompensatedStartup
open XuGap.Measured MeasureTheory
open scoped Matrix
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldWilsonAlong432(R:LinkRotation n)(β:ℝ)
    (p:OldPlaquetteIndex n)(U:Config n):
    Along R.flow (actualOldWilsonFactor432 β p) U:=by
  by_cases hp:p.2.1<p.2.2
  · simp only [actualOldWilsonFactor432,if_pos hp,actualChordSquared]
    exact (((along_const (-(β+2*actualCollarSlope)/2)).times
      ((along_const (2:ℝ)).sub (along_plaquette R U p.1 p.2.1 p.2.2).trace)).comp
      Real.contDiff_exp.contDiffAt).toComplex
  · simp only [actualOldWilsonFactor432,if_neg hp]
    exact along_const _

theorem actualOldCollarAlong432(R:LinkRotation n)
    (p:OldPlaquetteIndex n)(U:Config n):
    Along R.flow (actualOldCollarFactor432 p) U:=by
  by_cases hp:p.2.1<p.2.2
  · simp only [actualOldCollarFactor432,if_pos hp,actualCompensatedCollar,
      actualChordSquared,div_eq_mul_inv]
    exact (((along_collar (fun V=>along_plaquette R V p.1 p.2.1 p.2.2) U).times
      (along_const (collar (1:Mat2))⁻¹)).times
      (((along_const actualCollarSlope).times
        ((along_const (2:ℝ)).sub (along_plaquette R U p.1 p.2.1 p.2.2).trace)).comp
        Real.contDiff_exp.contDiffAt)).toComplex
  · simp only [actualOldCollarFactor432,if_neg hp]
    exact along_const _

/-- The actual convolution is strictly positive under the
protected smaller bump threshold. This proof uses the actual
value of its continuous nonnegative integrand at v=1, not a
global lower bound on every field. -/
theorem actualOldCollarPositiveSmall432(A:Mat2)
    (h:(240:ℝ)^2*(2-traceReal A)<1):0<collar A:=by
  let f:SU2→ℝ:=fun v=>cutoffBump (fundamental v)*
    cutoffBump (star A*fundamental v)
  have hC:Continuous f:=
    (cutoffBump_continuous.comp fundamental_continuous).mul
      (cutoffBump_continuous.comp (continuous_const.mul fundamental_continuous))
  have hI:Integrable f gaugeHaar:=
    integrableOn_univ.mp (hC.continuousOn.integrableOn_compact isCompact_univ)
  have hN:0≤f:=fun v=>mul_nonneg (cutoff_nonnegative _) (cutoff_nonnegative _)
  have ht:traceReal (star A)=traceReal A:=by
    simp [traceReal,Matrix.trace,Matrix.star_apply,Complex.star_def]
  have hb:0<cutoffBump (star A):=by
    rw [glue_bump,ht]
    unfold expNegInvGlue
    split_ifs with hh
    · exact Real.exp_pos _
    · linarith
  have hF:f (1:SU2)≠0:=by
    change cutoffBump (fundamental (1:SU2))*cutoffBump (star A*fundamental (1:SU2))≠0
    rw [show fundamental (1:SU2)=(1:Mat2) from rfl,mul_one,literal_bump_one]
    exact mul_ne_zero (Real.exp_ne_zero _) hb.ne'
  have hOpen:Measure.IsOpenPosMeasure gaugeHaar:=by
    change Measure.IsOpenPosMeasure (Measure.haarMeasure XuGap.ActualSU2HaarU01.wholeSU2)
    infer_instance
  letI:Measure.IsOpenPosMeasure gaugeHaar:=hOpen
  simpa [collar,f] using integral_pos_of_integrable_nonneg_nonzero hC hI hN hF

/-- The genuine fixed old flag set includes every vertex of
a failed p. Thus an untouched positive p has chord≤t and
small t protects the actual normalized k from zero. Inactive
nonpositive labels have k=1. Flagged labels never use this. -/
theorem actualOldUntouchedCollarNonzero432(t:ℝ)(ht:0≤t)(hsmall:t<1/240)
    (U:Config n)(p:OldPlaquetteIndex n)
    (hn:¬actualOldStartupTouched432 (actualOldStartupFlags432 t U) p):
    actualOldCollarFactor432 p U≠0:=by
  by_cases hp:p.2.1<p.2.2
  · have hc:=actualOldStartupUntouchedChord432 t U p hp hn
    let A:=plaquette U p.1 p.2.1 p.2.2
    have hx:actualChordSquared A<(1/240:ℝ)^2:=by
      by_cases h:0≤actualChordSquared A
      · have hsq:=Real.sq_sqrt h
        change Real.sqrt (actualChordSquared A)≤t at hc
        nlinarith [Real.sqrt_nonneg (actualChordSquared A)]
      · nlinarith
    have hpos:0<collar A:=actualOldCollarPositiveSmall432 A (by
      unfold actualChordSquared at hx
      nlinarith only [hx])
    simp only [actualOldCollarFactor432,if_pos hp,actualCompensatedCollar]
    exact_mod_cast (mul_pos (div_pos hpos literal_collar_one_positive) (Real.exp_pos _)).ne'
  · simp [actualOldCollarFactor432,hp]

end
end XuGap.ActualMicroscopicRowsU01
