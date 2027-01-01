import ActualPortSU2MatrixGroup432
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
namespace Paper
open YM Matrix Complex
open scoped Matrix.Norms.L2Operator ContDiff
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 400000
/-- A single fixed, flat-near-identity smooth trace cutoff, with no UV-scale
    dependence. The support threshold is the literal target 10^-3. -/
def actualPaperSmoothK432 (r:ℝ):ℝ :=
    Real.smoothTransition (2000000*(r-2+1/1000000))
def actualPaperSmoothCutoff432 (g:TargetMatrixSU2):ℝ :=
    actualPaperSmoothK432 g.val.trace.re
theorem actualPaperSmoothKDiff432 : ContDiff ℝ ∞ actualPaperSmoothK432 := by
  unfold actualPaperSmoothK432
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul ((contDiff_id.sub contDiff_const).add contDiff_const)))
theorem actualPaperSmoothCutoffRange432 (g:TargetMatrixSU2):
    0≤actualPaperSmoothCutoff432 g ∧ actualPaperSmoothCutoff432 g≤1:=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem actualPaperSmoothTargetTraceOne432(g:TargetMatrixSU2)
    (h:2-1/2000000≤g.val.trace.re):
    actualPaperSmoothCutoff432 g=1 :=by
  unfold actualPaperSmoothCutoff432 actualPaperSmoothK432
  apply Real.smoothTransition.one_of_one_le
  linarith
theorem actualPaperSmoothTargetTraceSupport432(g:TargetMatrixSU2)
    (h:actualPaperSmoothCutoff432 g≠0):
    2-1/1000000<g.val.trace.re :=by
  by_contra hn
  apply h
  unfold actualPaperSmoothCutoff432 actualPaperSmoothK432
  apply Real.smoothTransition.zero_of_nonpos
  linarith

theorem actualPaperSmoothNativeTrace432(u:YM.CF.SU.E):
    YM.CF.SU.group.chord u ^2 = 2-(YM.CF.SU.fund u).trace.re :=by
  rw [Gauge.chord_price]
  unfold Gauge.price Gauge.repDim
  change 2*(1-(YM.CF.SU.fund u).trace.re/2)=_
  ring
theorem actualPaperSmoothNativeFlat432(u:YM.CF.SU.E)
    (h:YM.CF.SU.group.chord u ^2≤1/2000000):
    actualPaperSmoothCutoff432 (actualPortSU2MatrixEquiv432 u)=1 :=by
  apply actualPaperSmoothTargetTraceOne432
  rw [actualPortSU2MatrixValue432]
  linarith [actualPaperSmoothNativeTrace432 u]
theorem actualPaperSmoothNativeSupport432(u:YM.CF.SU.E)
    (h:actualPaperSmoothCutoff432 (actualPortSU2MatrixEquiv432 u)≠0):
    YM.CF.SU.group.chord u<1/1000 :=by
  have hh:=actualPaperSmoothTargetTraceSupport432 _ h
  rw [actualPortSU2MatrixValue432] at hh
  have he:=actualPaperSmoothNativeTrace432 u
  nlinarith [sq_nonneg (YM.CF.SU.group.chord u-1/1000)]
theorem actualPaperSmoothSizeTrace432 (g : TargetMatrixSU2) : ‖g.val-1‖^2=|2-(trace g.val).re| := by
  obtain ⟨u,d⟩ := mem_specialUnitaryGroup_iff.mp g.property
  have a : star g.val=adjugate g.val := by
    have h1 : g.val*adjugate g.val=1 := by rw [mul_adjugate,d,one_smul]
    calc _ = star g.val*(g.val*adjugate g.val) := by rw [h1,mul_one]
      _ = _ := by rw [← mul_assoc,mem_unitaryGroup_iff'.mp u,one_mul]
  have e : star (g.val-1)*(g.val-1)=((2-(trace g.val).re : ℝ):ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have s : star g.val+g.val=trace g.val • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [a]; ext i j; fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two,trace_fin_two,add_comm]
    have r : trace g.val=((trace g.val).re:ℂ) := by
      have := congrArg trace a
      refine Complex.ext (by simp) ?_
      have t : star (trace g.val)=trace g.val := by
        rw [← trace_conjTranspose]; change trace (star g.val)=_
        rw [a]; simp [adjugate_fin_two,trace_fin_two,add_comm]
      simpa using Complex.conj_eq_iff_im.mp t
    calc _ = star g.val*g.val+1-(star g.val+g.val) := by rw [star_sub,star_one]; noncomm_ring
      _ = _ := by
        rw [mem_unitaryGroup_iff'.mp u,s,r]
        ext i j; simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]; push_cast
        simp only [ofReal_re]; ring
  have n := CStarRing.norm_star_mul_self (x:=g.val-1)
  rw [e,norm_smul,norm_one,mul_one,Complex.norm_real,Real.norm_eq_abs] at n
  rw [sq,n]

theorem actualPaperSmoothTargetSupportNorm432(g:TargetMatrixSU2)(h:actualPaperSmoothCutoff432 g≠0):
    ‖g.val-1‖≤1/1000 :=by
  have ht:=actualPaperSmoothTargetTraceSupport432 g h
  have hc : (trace g.val).re≤2 := by
    have b : ∀ i, ‖g.val i i‖≤1 := fun i=>entry_norm_bound_of_unitary (mem_specialUnitaryGroup_iff.mp g.property).1 i i
    rw [trace_fin_two,add_re]
    linarith [(re_le_norm (g.val 0 0)).trans (b 0),(re_le_norm (g.val 1 1)).trans (b 1)]
  have hs:=actualPaperSmoothSizeTrace432 g
  rw [abs_of_nonneg (sub_nonneg.mpr hc)] at hs
  nlinarith [sq_nonneg (‖g.val-1‖-1/1000)]
theorem actualPaperSmoothCutoffOne432 : actualPaperSmoothCutoff432 (1:TargetMatrixSU2)=1:=by
  apply actualPaperSmoothTargetTraceOne432
  change 2-1/2000000≤(trace (1:Matrix (Fin 2) (Fin 2) ℂ)).re
  rw [trace_one];norm_num
end
end Paper
#print axioms Paper.actualPaperSmoothKDiff432
#print axioms Paper.actualPaperSmoothNativeFlat432
#print axioms Paper.actualPaperSmoothNativeSupport432

#print axioms Paper.actualPaperSmoothTargetSupportNorm432
