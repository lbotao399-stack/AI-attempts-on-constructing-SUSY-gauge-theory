import ActualEllContourIntegrandAnalytic432
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Actual fixed physical contour entry differentiability under
the finite circle integral. All local analytic inputs are literal
physical historical metric and same positive root interval. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set Filter
open scoped BigOperators Matrix Topology Interval

theorem actualHistoryComplexBoxIsOpen432 (w:ℝ):IsOpen (actualHistoryComplexBox432 w):=by
  rw [show actualHistoryComplexBox432 w = (⋂ i:Fin 4, {p:HistMomentum | |(p i).re|<Real.pi+w} ∩ {p:HistMomentum | |(p i).im|<w}) by
    ext p; simp [actualHistoryComplexBox432]]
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
    simpa using (hasFDerivAt_id p).prodMk (hasFDerivAt_const p (t:ℂ))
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
  let emb:HistMomentum×ℝ→HistMomentum×ℂ:=fun pt=>(pt.1,(pt.2:ℂ))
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
  have hpre:Continuous (fun L:((HistMomentum×ℂ)→L[ℂ]ℂ)=>
      L.comp (ContinuousLinearMap.inl ℂ HistMomentum ℂ)):=by
    fun_prop
  have hpartial:ContinuousOn
      (fun pt:HistMomentum×ℝ=>fderiv ℂ (fun x=>F (x,(pt.2:ℂ))) pt.1)
      (U×ˢ Set.Icc (0:ℝ) 1):=by
    apply (hpre.comp_continuousOn hd).congr
    intro pt hp
    exact actualEllPartialFDeriv432 steps row a b pt.1 pt.2 (hA pt hp)
  intro p hp
  have hU:U∈𝓝 p:=(actualHistoryComplexBoxIsOpen432 w).mem_nhds hp
  have hF₂:∀t∈Set.Icc (0:ℝ) 1,DifferentiableOn ℂ (fun x=>F (x,(t:ℂ))) U:=by
    intro t ht x hx
    have h:=hA (x,t) ⟨hx,ht⟩
    apply DifferentiableAt.differentiableWithinAt
    exact h.differentiableAt.comp x (differentiableAt_id.prodMk differentiableAt_const)
  have hD:=intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (f:=fun x t=>F (x,(t:ℂ))) hU
    (by simpa [uIcc_of_le (by norm_num: (0:ℝ)≤1),Function.uncurry,emb] using hc)
    (by simpa [uIcc_of_le (by norm_num: (0:ℝ)≤1)] using hF₂)
    (by simpa [uIcc_of_le (by norm_num: (0:ℝ)≤1)] using hpartial)
  exact hD.differentiableAt.differentiableWithinAt

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualEllSymbolDifferentiableOn432
