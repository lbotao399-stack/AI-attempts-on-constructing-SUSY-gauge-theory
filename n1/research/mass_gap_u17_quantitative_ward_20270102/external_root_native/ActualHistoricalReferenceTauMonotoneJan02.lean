import ActualHistoricalChronologicalResetReentryJan02
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Exact delayed monotonicity of the original tau. This
stronger receipt does not need a fixed L shift or a comparison
ratio between distinct actual fitted beta values. Native source
candidate (no new native build). -/
namespace Step17Source.Occupied.Marked
open Set
noncomputable section

/-- Elementary quantitative log bound sufficient for the
derivative of (log u)^2-u/2 on u>=16. -/
theorem actualHistoricalLogQuarterJan02(u:ℝ)(hu:16≤u):Real.log u≤u/4:=by
  have hup:0<u:=by linarith
  have h2:Real.log 2≤1:=by
    have h:=Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    linarith
  have h16:Real.log 16≤4:=by
    rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]
    norm_num
    linarith
  have h:=Real.log_le_sub_one_of_pos (div_pos hup (show (0:ℝ)<16 by norm_num))
  rw [Real.log_div hup.ne' (by norm_num : (16:ℝ)≠0)] at h
  linarith

private def actualHistoricalLogTauAtLogJan02(u:ℝ):ℝ:=
  (Real.log u)^2-u/2

private theorem actualHistoricalLogTauAtLogDerivJan02(u:ℝ)(hu:16≤u):
    HasDerivAt actualHistoricalLogTauAtLogJan02
      (2*Real.log u*u⁻¹-1/2) u:=by
  have hup:0<u:=by linarith
  have ha:HasDerivAt (fun v:ℝ=>(Real.log v)^2)
      (2*Real.log u*u⁻¹) u:=by
    convert (Real.hasDerivAt_log hup.ne').pow 2 using 1 <;> norm_num
  have hb:HasDerivAt (fun v:ℝ=>v/2) (1/2) u:=by
    simpa using (hasDerivAt_id u).div_const 2
  exact ha.sub hb

private theorem actualHistoricalLogTauAtLogAntiJan02:
    AntitoneOn actualHistoricalLogTauAtLogJan02 (Ici 16):=by
  apply antitoneOn_of_deriv_nonpos (convex_Ici (16:ℝ))
  · intro u hu
    exact (actualHistoricalLogTauAtLogDerivJan02 u hu).continuousAt.continuousWithinAt
  · intro u hu
    have hu':u∈Ici (16:ℝ):=interior_subset hu
    exact (actualHistoricalLogTauAtLogDerivJan02 u hu').differentiableAt.differentiableWithinAt
  · intro u hu
    have hu':u∈Ici (16:ℝ):=interior_subset hu
    have hup:0<u:=by change 16≤u at hu';linarith
    rw [(actualHistoricalLogTauAtLogDerivJan02 u hu').deriv]
    have h:2*Real.log u/u≤(1/2:ℝ):=
      (div_le_iff₀ hup).mpr (by linarith [actualHistoricalLogQuarterJan02 u hu'])
    rw [div_eq_mul_inv] at h
    linarith

theorem actualHistoricalReferenceTauLogJan02(x:ℝ)(hx:0<x):
    Real.log (actualHistoricalReferenceTauJan02 x)=
      actualHistoricalLogTauAtLogJan02 (Real.log x):=by
  unfold actualHistoricalReferenceTauJan02 actualHistoricalLogTauAtLogJan02
  rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.2 hx).ne') (Real.exp_ne_zero _),
    Real.log_inv,Real.log_sqrt hx.le,Real.log_exp]
  ring

theorem actualHistoricalReferenceTauAntitoneJan02(x y:ℝ)
    (hx:0<x)(hxy:x≤y)(hlog:16≤Real.log x):
    actualHistoricalReferenceTauJan02 y≤actualHistoricalReferenceTauJan02 x:=by
  have hy:=hx.trans_le hxy
  have hlogxy:=Real.log_le_log hx hxy
  apply (Real.log_le_log_iff (actualHistoricalTauPosJan02 y hy)
    (actualHistoricalTauPosJan02 x hx)).mp
  rw [actualHistoricalReferenceTauLogJan02 y hy,actualHistoricalReferenceTauLogJan02 x hx]
  exact actualHistoricalLogTauAtLogAntiJan02 hlog (hlog.trans hlogxy) hlogxy

/-- Stronger variable-L reentry: tau is nonincreasing in the
literal chronological x_s, so old output weight even decreases
without assuming a constant shift. The old measured reset norm
still has to be supplied by the actual same-law producer. -/
theorem actualHistoricalMeasuredResetReentryDelayedJan02
    (x:ℝ)(L:ℕ→ℕ)(s:ℕ)(hL:∀j,1≤L (j+1))
    (hx:0<actualHistoricalReferenceXJan02 x L s)
    (hlog:16≤Real.log (actualHistoricalReferenceXJan02 x L s))
    (E K:ℝ)
    (hE:E≤actualHistoricalOutputWeightJan02 x L (s+1)/1000)
    (hK:K≤actualHistoricalOutputWeightJan02 x L (s+1)/1000):
    E≤16*actualHistoricalOutputWeightJan02 x L s∧
      K≤16*actualHistoricalOutputWeightJan02 x L s:=by
  have hτ0:=actualHistoricalReferenceTauAntitoneJan02 _ _ hx
    (actualHistoricalReferenceXMonotoneStepJan02 x L hL s) hlog
  have hnon:0≤actualHistoricalReferenceTauJan02 (actualHistoricalReferenceXJan02 x L s):=
    (actualHistoricalTauPosJan02 _ hx).le
  apply actualHistoricalMeasuredResetReentryJan02 x L s hL hx ?_ E K hE hK
  change actualHistoricalReferenceTauJan02 (actualHistoricalReferenceXJan02 x L (s+1))≤
    2*actualHistoricalReferenceTauJan02 (actualHistoricalReferenceXJan02 x L s)
  linarith

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualHistoricalReferenceTauAntitoneJan02
#print axioms Step17Source.Occupied.Marked.actualHistoricalMeasuredResetReentryDelayedJan02
