import ActualEllContourIntegrandAnalytic432
import ActualCompactParametricIntegralCore432
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Actual fixed physical contour entry differentiability under
the finite circle integral. All local analytic inputs are literal
physical historical metric and same positive root interval. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set Filter MeasureTheory Metric
open scoped BigOperators Matrix Topology Interval Matrix.Norms.Elementwise

theorem actualHistoryComplexBoxIsOpen432 (w:ℝ):IsOpen (actualHistoryComplexBox432 w):=by
  rw [show actualHistoryComplexBox432 w = (⋂ i:Fin 4, {p:HistMomentum | |(p i).re|<Real.pi+w} ∩ {p:HistMomentum | |(p i).im|<w}) by
    ext p; simp [actualHistoryComplexBox432] ]
  apply isOpen_iInter_of_finite
  intro i
  apply IsOpen.inter
  · exact isOpen_lt (Complex.continuous_re.comp (continuous_apply i)).abs continuous_const
  · exact isOpen_lt (Complex.continuous_im.comp (continuous_apply i)).abs continuous_const

theorem actualEllPartialFDeriv432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (a b:HistTwo)(p:HistMomentum)(t:ℝ)
    (hA:AnalyticAt ℂ (actualEllComplexIntegrand432 steps row a b) (p,(t:ℂ))):
    fderiv ℂ (fun x=>actualEllComplexIntegrand432 steps row a b (x,(t:ℂ))) p=
      (fderiv ℂ (actualEllComplexIntegrand432 steps row a b) (p,(t:ℂ))).comp
        (ContinuousLinearMap.inl ℂ HistMomentum ℂ):=by
  have hi:HasFDerivAt (fun x:HistMomentum=>(x,(t:ℂ)))
      (ContinuousLinearMap.inl ℂ HistMomentum ℂ) p:=by
    have hh:HasFDerivAt (fun x:HistMomentum=>(ContinuousLinearMap.inl ℂ HistMomentum ℂ) x + ((0:HistMomentum),(t:ℂ))) (ContinuousLinearMap.inl ℂ HistMomentum ℂ) p :=
      (ContinuousLinearMap.inl ℂ HistMomentum ℂ).hasFDerivAt.add_const _
    simpa only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using hh
  exact (hA.differentiableAt.hasFDerivAt.comp p hi).fderiv

theorem actualEllSymbolDifferentiableOn432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hm:0<row.fineRoot.lower)(hM:row.fineRoot.lower≤row.fineRoot.upper)
    (w:ℝ)
    (hBox:∀p∈actualHistoryComplexBox432 w,
      AnalyticAt ℂ (actualModifiedH (actualDiagonalHistory steps) row.σfine) p ∧
      ∀t∈Set.Icc (0:ℝ) 1,(actualEllContourMatrix432 steps row p t).det≠0)
    (a b:HistTwo):
    DifferentiableOn ℂ
      (fun p=>actualEllSymbol (actualDiagonalHistory steps) row.σfine row.cdfine row.fineRoot p a b)
      (actualHistoryComplexBox432 w):=by
  let U:=actualHistoryComplexBox432 w
  let F:=actualEllComplexIntegrand432 steps row a b
  let emb:HistMomentum×ℝ→HistMomentum × ℂ:=fun pt=>(pt.1,(pt.2:ℂ))
  have he:Continuous emb:=continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)
  have hA:∀pt∈U×ˢ Set.Icc (0:ℝ) 1,AnalyticAt ℂ F (emb pt):=by
    intro pt hp
    exact actualEllComplexIntegrandAnalyticAt432 steps row hm hM a b pt.1 pt.2
      (hBox pt.1 hp.1).1 ((hBox pt.1 hp.1).2 pt.2 hp.2)
  have hc:ContinuousOn (fun pt=>F (emb pt)) (U×ˢ Set.Icc (0:ℝ) 1):=by
    intro pt hp
    exact ((hA pt hp).continuousAt.comp he.continuousAt).continuousWithinAt
  have hd:ContinuousOn (fun pt=>fderiv ℂ F (emb pt)) (U×ˢ Set.Icc (0:ℝ) 1):=by
    intro pt hp
    have h1:ContDiffAt ℂ 1 F (emb pt):=(hA pt hp).contDiffAt
    exact (h1.continuousAt_fderiv (by norm_num) |>.comp he.continuousAt).continuousWithinAt
  have hpre:Continuous (fun L:((HistMomentum × ℂ)→L[ℂ]ℂ)=>
      L.comp (ContinuousLinearMap.inl ℂ HistMomentum ℂ)):=by
    fun_prop
  have hpartial:ContinuousOn
      (fun pt:HistMomentum×ℝ=>fderiv ℂ (fun x=>F (x,(pt.2:ℂ))) pt.1)
      (U×ˢ Set.Icc (0:ℝ) 1):=by
    apply (hpre.comp_continuousOn hd).congr
    intro pt hp
    exact actualEllPartialFDeriv432 steps row a b pt.1 pt.2 (hA pt hp)
  have hF₂:∀x∈U,∀t∈Set.Icc (0:ℝ) 1,DifferentiableAt ℂ (fun q=>F (q,(t:ℂ))) x:=by
    intro x hx t ht
    have ha:=hA (x,t) ⟨hx,ht⟩
    have he2:DifferentiableAt ℂ (fun q:HistMomentum=>(q,(t:ℂ))) x := by
      simpa only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using ((ContinuousLinearMap.inl ℂ HistMomentum ℂ).differentiableAt.add_const ((0:HistMomentum),(t:ℂ)))
    exact ha.differentiableAt.comp x he2
  have hInt := actualCompactParametricIntegralDifferentiable432
    (fun (x:HistMomentum) (t:ℝ)=>F (x,(t:ℂ))) U
    (actualHistoryComplexBoxIsOpen432 w) hc hpartial hF₂
  exact hInt.congr (fun p _ => (actualEllSymbolLiteralIntegral432 steps row a b p).symm)


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualEllSymbolDifferentiableOn432
