import ActualOrdinaryBareUniformContourDet432
import ActualEllContourIntegralDerivative432

/-! Actual ordinary-only modified contour integrand and literal
integral derivative. Same native radius and normalized circle
phase; bare prior split, not hard-two. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators Matrix Interval Topology

def actualBareEllComplexContourMatrix432 (steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(pt:HistMomentum×ℂ):Matrix HistTwo HistTwo ℂ:=
  actualEllComplexContourPoint432 row pt.2 • (1:Matrix HistTwo HistTwo ℂ)-
    (actualModifiedH (actualOrdinaryBareDiagonalHistory432 steps) row.σfine pt.1-
      (row.cdfine:ℂ) • 1)

theorem actualBareEllComplexContourMatrixAnalyticAt432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (p:HistMomentum)(t:ℂ)
    (hH:AnalyticAt ℂ (actualModifiedH (actualOrdinaryBareDiagonalHistory432 steps) row.σfine) p):
    AnalyticAt ℂ (actualBareEllComplexContourMatrix432 steps row) (p,t):=by
  apply analyticAt_pi_iff.mpr
  intro i
  apply analyticAt_pi_iff.mpr
  intro j
  simp only [actualBareEllComplexContourMatrix432,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  have hz:AnalyticAt ℂ (fun pt:HistMomentum×ℂ=>actualEllComplexContourPoint432 row pt.2) (p,t):=
    (actualEllComplexContourPointAnalytic432 row t).comp analyticAt_snd
  have hentry:= (analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp hH) i)) j
  exact (hz.mul analyticAt_const).sub ((hentry.comp analyticAt_fst).sub analyticAt_const)

theorem actualBareEllComplexContourInvAnalyticAt432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (p:HistMomentum)(t:ℝ)
    (hH:AnalyticAt ℂ (actualModifiedH (actualOrdinaryBareDiagonalHistory432 steps) row.σfine) p)
    (hd:(actualBareEllContourMatrix432 steps row p t).det≠0):
    AnalyticAt ℂ (fun pt:HistMomentum×ℂ=>(actualBareEllComplexContourMatrix432 steps row pt)⁻¹)
      (p,(t:ℂ)):=by
  apply actualContourMatrixInvAnalyticAt432
  · exact actualBareEllComplexContourMatrixAnalyticAt432 steps row p t hH
  · exact hd

def actualBareEllComplexIntegrand432 (steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(a b:HistTwo)(pt:HistMomentum×ℂ):ℂ:=
  Complex.exp (Complex.log (actualEllComplexContourPoint432 row pt.2)/2)*
    ((actualBareEllComplexContourMatrix432 steps row pt)⁻¹ a b)*
    ((row.fineRoot.upper/2:ℝ):ℂ)*Complex.exp ((2*Real.pi:ℂ)*Complex.I*pt.2)

theorem actualBareEllComplexIntegrandAnalyticAt432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hm:0<row.fineRoot.lower)(hM:row.fineRoot.lower≤row.fineRoot.upper)
    (a b:HistTwo)(p:HistMomentum)(t:ℝ)
    (hH:AnalyticAt ℂ (actualModifiedH (actualOrdinaryBareDiagonalHistory432 steps) row.σfine) p)
    (hd:(actualBareEllContourMatrix432 steps row p t).det≠0):
    AnalyticAt ℂ (actualBareEllComplexIntegrand432 steps row a b) (p,(t:ℂ)):=by
  have hz:AnalyticAt ℂ (fun pt:HistMomentum×ℂ=>actualEllComplexContourPoint432 row pt.2)
      (p,(t:ℂ)):=(actualEllComplexContourPointAnalytic432 row t).comp analyticAt_snd
  have hsl:actualEllComplexContourPoint432 row (t:ℂ)∈Complex.slitPlane:=by
    apply Complex.mem_slitPlane_iff.mpr
    exact Or.inl (actualEllContourPointRePositive432 row hm hM t)
  have hs:=Complex.analyticAt_exp.comp ((hz.clog hsl).div_const (2:ℂ))
  have hR:=actualBareEllComplexContourInvAnalyticAt432 steps row p t hH hd
  have hRab:AnalyticAt ℂ (fun pt:HistMomentum×ℂ=>(actualBareEllComplexContourMatrix432 steps row pt)⁻¹ a b)
      (p,(t:ℂ)):=(analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp hR) a)) b
  have hp:AnalyticAt ℂ (fun pt:HistMomentum×ℂ=>Complex.exp ((2*Real.pi:ℂ)*Complex.I*pt.2))
      (p,(t:ℂ)):=Complex.analyticAt_exp.comp (analyticAt_const.mul analyticAt_snd)
  exact ((hs.mul hRab).mul analyticAt_const).mul hp

/-- The real restriction is definitionally the actual source,
not a surrogate Cauchy formula with a different normalization. -/
theorem actualBareEllSymbolLiteralIntegral432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(a b:HistTwo)(p:HistMomentum):
    actualEllSymbol (actualOrdinaryBareDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot p a b=
      ∫ t in (0:ℝ)..1,actualBareEllComplexIntegrand432 steps row a b (p,(t:ℂ)):=rfl

theorem actualBareEllPartialFDeriv432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (a b:HistTwo)(p:HistMomentum)(t:ℝ)
    (hA:AnalyticAt ℂ (actualBareEllComplexIntegrand432 steps row a b) (p,(t:ℂ))):
    fderiv ℂ (fun x=>actualBareEllComplexIntegrand432 steps row a b (x,(t:ℂ))) p=
      (fderiv ℂ (actualBareEllComplexIntegrand432 steps row a b) (p,(t:ℂ))).comp
        (ContinuousLinearMap.inl ℂ HistMomentum ℂ):=by
  have hi:HasFDerivAt (fun x:HistMomentum=>(x,(t:ℂ)))
      (ContinuousLinearMap.inl ℂ HistMomentum ℂ) p:=by
    simpa using (hasFDerivAt_id p).prodMk (hasFDerivAt_const p (t:ℂ))
  exact (hA.differentiableAt.hasFDerivAt.comp p hi).fderiv

theorem actualBareEllSymbolDifferentiableOn432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hm:0<row.fineRoot.lower)(hM:row.fineRoot.lower≤row.fineRoot.upper)
    (w:ℝ)
    (hBox:∀p∈actualHistoryComplexBox432 w,
      AnalyticAt ℂ (actualModifiedH (actualOrdinaryBareDiagonalHistory432 steps) row.σfine) p ∧
      ∀t∈Set.Icc (0:ℝ) 1,(actualBareEllContourMatrix432 steps row p t).det≠0)
    (a b:HistTwo):
    DifferentiableOn ℂ
      (fun p=>actualEllSymbol (actualOrdinaryBareDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot p a b)
      (actualHistoryComplexBox432 w):=by
  let U:=actualHistoryComplexBox432 w
  let F:=actualBareEllComplexIntegrand432 steps row a b
  let emb:HistMomentum×ℝ→HistMomentum×ℂ:=fun pt=>(pt.1,(pt.2:ℂ))
  have he:Continuous emb:=continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)
  have hA:∀pt∈U×ˢ Set.Icc (0:ℝ) 1,AnalyticAt ℂ F (emb pt):=by
    intro pt hp
    exact actualBareEllComplexIntegrandAnalyticAt432 steps row hm hM a b pt.1 pt.2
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
    exact actualBareEllPartialFDeriv432 steps row a b pt.1 pt.2 (hA pt hp)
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
#print axioms Step17Source.Occupied.HardTwo.actualBareEllSymbolDifferentiableOn432
