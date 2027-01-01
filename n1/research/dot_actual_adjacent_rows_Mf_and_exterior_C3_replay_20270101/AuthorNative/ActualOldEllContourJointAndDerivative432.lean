import ActualOldUniformContourStageInterval432
import ActualEllContourIntegralDerivative432
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set Filter MeasureTheory Metric
open scoped BigOperators Matrix Topology Interval Matrix.Norms.Elementwise
def actualOldEllContourMatrix432 (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (p:HistMomentum)(t:ℝ):Matrix HistTwo HistTwo ℂ:=
  actualEllContourPoint432 row t • (1:Matrix HistTwo HistTwo ℂ)-
    (actualModifiedH (actualOldDiagonalHistory432 steps) row.σfine p-(row.cdfine:ℂ) • 1)
def actualOldEllComplexContourMatrix432 (steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(pt:HistMomentum × ℂ):Matrix HistTwo HistTwo ℂ:=
  actualEllComplexContourPoint432 row pt.2 • (1:Matrix HistTwo HistTwo ℂ)-
    (actualModifiedH (actualOldDiagonalHistory432 steps) row.σfine pt.1-
      (row.cdfine:ℂ) • 1)

theorem actualOldEllComplexContourMatrixAnalyticAt432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (p:HistMomentum)(t:ℂ)
    (hH:AnalyticAt ℂ (actualModifiedH (actualOldDiagonalHistory432 steps) row.σfine) p):
    AnalyticAt ℂ (actualOldEllComplexContourMatrix432 steps row) (p,t):=by
  apply analyticAt_pi_iff.mpr
  intro i
  apply analyticAt_pi_iff.mpr
  intro j
  simp only [actualOldEllComplexContourMatrix432,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  have hz:AnalyticAt ℂ (fun pt:HistMomentum × ℂ=>actualEllComplexContourPoint432 row pt.2) (p,t):=
    AnalyticAt.comp (g:=actualEllComplexContourPoint432 row) (f:=fun pt:HistMomentum × ℂ=>pt.2) (actualEllComplexContourPointAnalytic432 row t) analyticAt_snd
  have hentry:= (analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp hH) i)) j
  have hE : AnalyticAt ℂ (fun pt:HistMomentum × ℂ => actualModifiedH (actualOldDiagonalHistory432 steps) row.σfine pt.1 i j) (p,t):=
    AnalyticAt.comp (g:=fun q=>actualModifiedH (actualOldDiagonalHistory432 steps) row.σfine q i j) (f:=fun pt:HistMomentum × ℂ=>pt.1) hentry analyticAt_fst
  exact (hz.mul analyticAt_const).sub (hE.sub analyticAt_const)

theorem actualOldEllComplexContourInvAnalyticAt432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (p:HistMomentum)(t:ℝ)
    (hH:AnalyticAt ℂ (actualModifiedH (actualOldDiagonalHistory432 steps) row.σfine) p)
    (hd:(actualOldEllContourMatrix432 steps row p t).det≠0):
    AnalyticAt ℂ (fun pt:HistMomentum × ℂ=>(actualOldEllComplexContourMatrix432 steps row pt)⁻¹)
      (p,(t:ℂ)):=by
  apply actualContourMatrixInvAnalyticAt432
  · exact actualOldEllComplexContourMatrixAnalyticAt432 steps row p t hH
  · exact hd

def actualOldEllComplexIntegrand432 (steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(a b:HistTwo)(pt:HistMomentum × ℂ):ℂ:=
  Complex.exp (Complex.log (actualEllComplexContourPoint432 row pt.2)/2)*
    ((actualOldEllComplexContourMatrix432 steps row pt)⁻¹ a b)*
    ((row.fineRoot.upper/2:ℝ):ℂ)*Complex.exp ((2*Real.pi:ℂ)*Complex.I*pt.2)

theorem actualOldEllComplexIntegrandAnalyticAt432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hm:0<row.fineRoot.lower)(hM:row.fineRoot.lower≤row.fineRoot.upper)
    (a b:HistTwo)(p:HistMomentum)(t:ℝ)
    (hH:AnalyticAt ℂ (actualModifiedH (actualOldDiagonalHistory432 steps) row.σfine) p)
    (hd:(actualOldEllContourMatrix432 steps row p t).det≠0):
    AnalyticAt ℂ (actualOldEllComplexIntegrand432 steps row a b) (p,(t:ℂ)):=by
  have hz:AnalyticAt ℂ (fun pt:HistMomentum × ℂ=>actualEllComplexContourPoint432 row pt.2)
      (p,(t:ℂ)):=AnalyticAt.comp (g:=actualEllComplexContourPoint432 row) (f:=fun pt:HistMomentum × ℂ=>pt.2) (actualEllComplexContourPointAnalytic432 row t) analyticAt_snd
  have hsl:actualEllComplexContourPoint432 row (t:ℂ)∈Complex.slitPlane:=by
    apply Complex.mem_slitPlane_iff.mpr
    exact Or.inl (actualEllContourPointRePositive432 row hm hM t)
  have hs:=((hz.clog hsl).div_const (c:=2)).cexp
  have hR:=actualOldEllComplexContourInvAnalyticAt432 steps row p t hH hd
  have hRab:AnalyticAt ℂ (fun pt:HistMomentum × ℂ=>(actualOldEllComplexContourMatrix432 steps row pt)⁻¹ a b)
      (p,(t:ℂ)):=(analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp hR) a)) b
  have hp:AnalyticAt ℂ (fun pt:HistMomentum × ℂ=>Complex.exp ((2*Real.pi:ℂ)*Complex.I*pt.2))
      (p,(t:ℂ)):=(analyticAt_const.mul analyticAt_snd).cexp
  exact ((hs.mul hRab).mul analyticAt_const).mul hp

/-- The real restriction is definitionally the actual source,
not a surrogate Cauchy formula with a different normalization. -/
theorem actualOldEllSymbolLiteralIntegral432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(a b:HistTwo)(p:HistMomentum):
    actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot p a b=
      ∫ t in (0:ℝ)..1,actualOldEllComplexIntegrand432 steps row a b (p,(t:ℂ)):=rfl

theorem actualOldEllPartialFDeriv432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (a b:HistTwo)(p:HistMomentum)(t:ℝ)
    (hA:AnalyticAt ℂ (actualOldEllComplexIntegrand432 steps row a b) (p,(t:ℂ))):
    fderiv ℂ (fun x=>actualOldEllComplexIntegrand432 steps row a b (x,(t:ℂ))) p=
      (fderiv ℂ (actualOldEllComplexIntegrand432 steps row a b) (p,(t:ℂ))).comp
        (ContinuousLinearMap.inl ℂ HistMomentum ℂ):=by
  have hi:HasFDerivAt (fun x:HistMomentum=>(x,(t:ℂ)))
      (ContinuousLinearMap.inl ℂ HistMomentum ℂ) p:=by
    have hh:HasFDerivAt (fun x:HistMomentum=>(ContinuousLinearMap.inl ℂ HistMomentum ℂ) x + ((0:HistMomentum),(t:ℂ))) (ContinuousLinearMap.inl ℂ HistMomentum ℂ) p :=
      (ContinuousLinearMap.inl ℂ HistMomentum ℂ).hasFDerivAt.add_const _
    simpa only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using hh
  exact (hA.differentiableAt.hasFDerivAt.comp p hi).fderiv

theorem actualOldEllSymbolDifferentiableOn432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hm:0<row.fineRoot.lower)(hM:row.fineRoot.lower≤row.fineRoot.upper)
    (w:ℝ)
    (hBox:∀p∈actualHistoryComplexBox432 w,
      AnalyticAt ℂ (actualModifiedH (actualOldDiagonalHistory432 steps) row.σfine) p ∧
      ∀t∈Set.Icc (0:ℝ) 1,(actualOldEllContourMatrix432 steps row p t).det≠0)
    (a b:HistTwo):
    DifferentiableOn ℂ
      (fun p=>actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot p a b)
      (actualHistoryComplexBox432 w):=by
  let U:=actualHistoryComplexBox432 w
  let F:=actualOldEllComplexIntegrand432 steps row a b
  let emb:HistMomentum×ℝ→HistMomentum × ℂ:=fun pt=>(pt.1,(pt.2:ℂ))
  have he:Continuous emb:=continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)
  have hA:∀pt∈U×ˢ Set.Icc (0:ℝ) 1,AnalyticAt ℂ F (emb pt):=by
    intro pt hp
    exact actualOldEllComplexIntegrandAnalyticAt432 steps row hm hM a b pt.1 pt.2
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
    exact actualOldEllPartialFDeriv432 steps row a b pt.1 pt.2 (hA pt hp)
  have hF₂:∀x∈U,∀t∈Set.Icc (0:ℝ) 1,DifferentiableAt ℂ (fun q=>F (q,(t:ℂ))) x:=by
    intro x hx t ht
    have ha:=hA (x,t) ⟨hx,ht⟩
    have he2:DifferentiableAt ℂ (fun q:HistMomentum=>(q,(t:ℂ))) x := by
      simpa only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using ((ContinuousLinearMap.inl ℂ HistMomentum ℂ).differentiableAt.add_const ((0:HistMomentum),(t:ℂ)))
    exact ha.differentiableAt.comp x he2
  have hInt := actualCompactParametricIntegralDifferentiable432
    (fun (x:HistMomentum) (t:ℝ)=>F (x,(t:ℂ))) U
    (actualHistoryComplexBoxIsOpen432 w) hc hpartial hF₂
  exact hInt.congr (fun p _ => (actualOldEllSymbolLiteralIntegral432 steps row a b p).symm)



end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldEllSymbolDifferentiableOn432
#print axioms Step17Source.Occupied.HardTwo.actualOldEllSymbolLiteralIntegral432
