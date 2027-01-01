import ActualOldNativeRootContourIntegrandRealAnalytic432
import ActualEllContourIntegralDerivative432
import Mathlib.Analysis.Normed.Operator.Basic

/-! Literal compact contour integral differentiability. Joint real
analyticity provides continuous partial derivatives; actual complex
momentum differentiability is restored by exact restriction-isometry.
No arbitrary complex differentiation of a conjugated argument. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise Topology Interval
open Set MeasureTheory Filter

theorem actualOldNativeRootPartialRealFDeriv432
    (F:HistMomentum × ℂ→ℂ)(p:HistMomentum)(t:ℝ)(hA:AnalyticAt ℝ F (p,(t:ℂ))):
    fderiv ℝ (fun x=>F (x,(t:ℂ))) p=
      (fderiv ℝ F (p,(t:ℂ))).comp (ContinuousLinearMap.inl ℝ HistMomentum ℂ):=by
  have hi:HasFDerivAt (fun x:HistMomentum=>(x,(t:ℂ)))
      (ContinuousLinearMap.inl ℝ HistMomentum ℂ) p:=by
    have hh:HasFDerivAt (fun x:HistMomentum=>(ContinuousLinearMap.inl ℝ HistMomentum ℂ) x + ((0:HistMomentum),(t:ℂ)))
        (ContinuousLinearMap.inl ℝ HistMomentum ℂ) p :=
      (ContinuousLinearMap.inl ℝ HistMomentum ℂ).hasFDerivAt.add_const _
    simpa only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using hh
  exact (hA.differentiableAt.hasFDerivAt.comp p hi).fderiv

theorem actualOldNativePositiveRootDifferentiableOn432
    {I:Type}[Fintype I][DecidableEq I](B:HistMomentum→Matrix I I ℂ)(m M w:ℝ)
    (hm:0<m)(hmM:m≤M)
    (hA:∀p∈actualHistoryComplexBox432 w,∀i j,AnalyticAt ℝ (fun q=>B q i j) p)
    (hD:∀p∈actualHistoryComplexBox432 w,∀i j,DifferentiableAt ℂ (fun q=>B q i j) p)
    (hSafe:∀p∈actualHistoryComplexBox432 w,∀t∈Set.Icc (0:ℝ) 1,
      (actualOldNativeRootContourMatrix432 B m M p t).det≠0)(a b:I):
    DifferentiableOn ℂ (fun p=>actualPositiveContourRoot m M B p a b) (actualHistoryComplexBox432 w):=by
  let U:=actualHistoryComplexBox432 w
  let F:=actualOldNativeRootContourIntegrand432 B m M a b
  let emb:HistMomentum × ℝ→HistMomentum × ℂ:=fun pt=>(pt.1,(pt.2:ℂ))
  have he:Continuous emb:=continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)
  have hReal:∀pt∈U×ˢ Set.Icc (0:ℝ) 1,AnalyticAt ℝ F (emb pt):=by
    intro pt hpt
    exact actualOldNativeRootContourIntegrandRealAnalytic432 B m M hm hmM a b pt.1 pt.2
      (hA pt.1 hpt.1) (hSafe pt.1 hpt.1 pt.2 hpt.2)
  have hDiff:∀p∈U,∀t∈Set.Icc (0:ℝ) 1,DifferentiableAt ℂ (fun q=>F (q,(t:ℂ))) p:=
    fun p hp t ht=>actualOldNativeRootContourIntegrandDifferentiable432 B m M a b p t
      (hD p hp) (hSafe p hp t ht)
  have hc:ContinuousOn (fun pt=>F (emb pt)) (U×ˢ Set.Icc (0:ℝ) 1):=by
    intro pt hp
    exact ((hReal pt hp).continuousAt.comp he.continuousAt).continuousWithinAt
  have hd:ContinuousOn (fun pt=>fderiv ℝ F (emb pt)) (U×ˢ Set.Icc (0:ℝ) 1):=by
    intro pt hp
    have h1:ContDiffAt ℝ 1 F (emb pt):=(hReal pt hp).contDiffAt
    exact (h1.continuousAt_fderiv (by norm_num) |>.comp he.continuousAt).continuousWithinAt
  have hpre:Continuous (fun L:((HistMomentum × ℂ)→L[ℝ]ℂ)=>
      L.comp (ContinuousLinearMap.inl ℝ HistMomentum ℂ)):=by fun_prop
  let e: (HistMomentum→L[ℂ]ℂ)→ₗᵢ[ℝ] (HistMomentum→L[ℝ]ℂ):=
    ContinuousLinearMap.restrictScalarsIsometry ℂ HistMomentum ℂ ℝ ℝ
  have hpartial:ContinuousOn
      (fun pt:HistMomentum × ℝ=>fderiv ℂ (fun x=>F (x,(pt.2:ℂ))) pt.1)
      (U×ˢ Set.Icc (0:ℝ) 1):=by
    apply e.isometry.comp_continuousOn_iff.mp
    apply (hpre.comp_continuousOn hd).congr
    intro pt hp
    change (fderiv ℂ (fun x=>F (x,(pt.2:ℂ))) pt.1).restrictScalars ℝ=_
    rw [←(hDiff pt.1 hp.1 pt.2 hp.2).fderiv_restrictScalars ℝ]
    exact actualOldNativeRootPartialRealFDeriv432 F pt.1 pt.2 (hReal pt hp)
  have hInt:=actualCompactParametricIntegralDifferentiable432
    (fun (x:HistMomentum) (t:ℝ)=>F (x,(t:ℂ))) U
    (actualHistoryComplexBoxIsOpen432 w) hc hpartial hDiff
  exact hInt.congr (fun p _=>rfl)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativePositiveRootDifferentiableOn432
