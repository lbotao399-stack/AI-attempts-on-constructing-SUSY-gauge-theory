import ActualPaperSmoothFixedCutoffLight432
namespace Paper
open YM Matrix Complex
open scoped ContDiff Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 400000
/-- Radius chosen once after the actual physical Guard, not a vanishing
UV-dependent radius. The target permits any smaller positive radius. -/
def actualPaperSmoothRadiusK432 (r t:ℝ):ℝ :=
    Real.smoothTransition ((2/r^2)*(t-2+r^2))
def actualPaperSmoothRadiusCutoff432 (r:ℝ)(g:TargetMatrixSU2):ℝ :=
    actualPaperSmoothRadiusK432 r g.val.trace.re
theorem actualPaperSmoothRadiusDiff432(r:ℝ):
    ContDiff ℝ ∞ (actualPaperSmoothRadiusK432 r):=by
  unfold actualPaperSmoothRadiusK432
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).add contDiff_const))
theorem actualPaperSmoothRadiusRange432(r:ℝ)(g:TargetMatrixSU2):
    0≤actualPaperSmoothRadiusCutoff432 r g∧actualPaperSmoothRadiusCutoff432 r g≤1:=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
theorem actualPaperSmoothRadiusTraceFlat432 {r:ℝ}(hr:0<r)(g:TargetMatrixSU2)
    (h:2-r^2/2≤g.val.trace.re):
    actualPaperSmoothRadiusCutoff432 r g=1:=by
  unfold actualPaperSmoothRadiusCutoff432 actualPaperSmoothRadiusK432
  apply Real.smoothTransition.one_of_one_le
  have h0:0<r^2:=sq_pos_of_pos hr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ h0).mpr
  nlinarith
theorem actualPaperSmoothRadiusTraceSupport432 {r:ℝ}(hr:0<r)(g:TargetMatrixSU2)
    (h:actualPaperSmoothRadiusCutoff432 r g≠0):
    2-r^2<g.val.trace.re:=by
  by_contra hn
  apply h
  unfold actualPaperSmoothRadiusCutoff432 actualPaperSmoothRadiusK432
  apply Real.smoothTransition.zero_of_nonpos
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
theorem actualPaperSmoothRadiusNativeFlat432 {r:ℝ}(hr:0<r)(u:YM.CF.SU.E)
    (h:YM.CF.SU.group.chord u^2≤r^2/2):
    actualPaperSmoothRadiusCutoff432 r (actualPortSU2MatrixEquiv432 u)=1:=by
  apply actualPaperSmoothRadiusTraceFlat432 hr
  rw [actualPortSU2MatrixValue432]
  linarith [actualPaperSmoothNativeTrace432 u]
theorem actualPaperSmoothRadiusNativeSupport432 {r:ℝ}(hr:0<r)(u:YM.CF.SU.E)
    (h:actualPaperSmoothRadiusCutoff432 r (actualPortSU2MatrixEquiv432 u)≠0):
    YM.CF.SU.group.chord u<r:=by
  have hh:=actualPaperSmoothRadiusTraceSupport432 hr _ h
  rw [actualPortSU2MatrixValue432] at hh
  have he:=actualPaperSmoothNativeTrace432 u
  by_contra hn
  have hq : r^2≤YM.CF.SU.group.chord u^2 := pow_le_pow_left₀ hr.le (le_of_not_gt hn) 2
  linarith
theorem actualPaperSmoothRadiusOne432 {r:ℝ}(hr:0<r):
    actualPaperSmoothRadiusCutoff432 r (1:TargetMatrixSU2)=1:=by
  apply actualPaperSmoothRadiusTraceFlat432 hr
  change 2-r^2/2≤(trace (1:Matrix (Fin 2) (Fin 2) ℂ)).re
  rw [trace_one]
  norm_num <;> positivity
theorem actualPaperSmoothRadiusTargetNorm432 {r:ℝ}(hr:0<r)(g:TargetMatrixSU2)
    (h:actualPaperSmoothRadiusCutoff432 r g≠0):‖g.val-1‖<r:=by
  have ht:=actualPaperSmoothRadiusTraceSupport432 hr g h
  have hc : (trace g.val).re≤2 := by
    have b : ∀ i, ‖g.val i i‖≤1 := fun i=>entry_norm_bound_of_unitary (mem_specialUnitaryGroup_iff.mp g.property).1 i i
    rw [trace_fin_two,add_re]
    linarith [(re_le_norm (g.val 0 0)).trans (b 0),(re_le_norm (g.val 1 1)).trans (b 1)]
  have hs:=actualPaperSmoothSizeTrace432 g
  rw [abs_of_nonneg (sub_nonneg.mpr hc)] at hs
  by_contra hn
  have hq : r^2≤‖g.val-1‖^2 := pow_le_pow_left₀ hr.le (le_of_not_gt hn) 2
  linarith
end
end Paper
#print axioms Paper.actualPaperSmoothRadiusDiff432
#print axioms Paper.actualPaperSmoothRadiusRange432
#print axioms Paper.actualPaperSmoothRadiusNativeFlat432
#print axioms Paper.actualPaperSmoothRadiusNativeSupport432
#print axioms Paper.actualPaperSmoothRadiusOne432
#print axioms Paper.actualPaperSmoothRadiusTargetNorm432
