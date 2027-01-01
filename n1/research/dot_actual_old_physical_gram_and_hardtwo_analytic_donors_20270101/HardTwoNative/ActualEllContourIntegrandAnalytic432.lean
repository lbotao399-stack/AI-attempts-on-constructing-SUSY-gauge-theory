import ActualEllContourJointAnalytic432
import ActualEllContourRealSpectralSafe432
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The exact actual positive root integrand, including the
normalized circle factor of the native actualPositiveContourRoot.
Its holomorphic continuation is only local in the circle variable. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise

def actualEllComplexIntegrand432 (steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(a b:HistTwo)(pt:HistMomentum × ℂ):ℂ:=
  Complex.exp (Complex.log (actualEllComplexContourPoint432 row pt.2)/2)*
    ((actualEllComplexContourMatrix432 steps row pt)⁻¹ a b)*
    ((row.fineRoot.upper/2:ℝ):ℂ)*Complex.exp ((2*Real.pi:ℂ)*Complex.I*pt.2)

theorem actualEllContourPointRePositive432 (row:ActualOrdinaryRowConstants)
    (hm:0<row.fineRoot.lower)(hM:row.fineRoot.lower≤row.fineRoot.upper)(t:ℝ):
    0<(actualEllContourPoint432 row t).re:=by
  have h:=actualEllContourDistance432 row (hm.le.trans hM) t
  have hb:=Complex.abs_re_le_norm
    (actualEllContourPoint432 row t-(((row.fineRoot.lower+row.fineRoot.upper)/2:ℝ):ℂ))
  rw [h] at hb
  simp only [Complex.sub_re,Complex.ofReal_re] at hb
  linarith [(abs_le.mp hb).1]

theorem actualEllComplexIntegrandAnalyticAt432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hm:0<row.fineRoot.lower)(hM:row.fineRoot.lower≤row.fineRoot.upper)
    (a b:HistTwo)(p:HistMomentum)(t:ℝ)
    (hH:AnalyticAt ℂ (actualModifiedH (actualDiagonalHistory steps) row.σfine) p)
    (hd:(actualEllContourMatrix432 steps row p t).det≠0):
    AnalyticAt ℂ (actualEllComplexIntegrand432 steps row a b) (p,(t:ℂ)):=by
  have hz:AnalyticAt ℂ (fun pt:HistMomentum × ℂ=>actualEllComplexContourPoint432 row pt.2)
      (p,(t:ℂ)):=AnalyticAt.comp (g:=actualEllComplexContourPoint432 row) (f:=fun pt:HistMomentum × ℂ=>pt.2) (actualEllComplexContourPointAnalytic432 row t) analyticAt_snd
  have hsl:actualEllComplexContourPoint432 row (t:ℂ)∈Complex.slitPlane:=by
    apply Complex.mem_slitPlane_iff.mpr
    exact Or.inl (actualEllContourPointRePositive432 row hm hM t)
  have hs:=((hz.clog hsl).div_const (c:=2)).cexp
  have hR:=actualEllComplexContourInvAnalyticAt432 steps row p t hH hd
  have hRab:AnalyticAt ℂ (fun pt:HistMomentum × ℂ=>(actualEllComplexContourMatrix432 steps row pt)⁻¹ a b)
      (p,(t:ℂ)):=(analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp hR) a)) b
  have hp:AnalyticAt ℂ (fun pt:HistMomentum × ℂ=>Complex.exp ((2*Real.pi:ℂ)*Complex.I*pt.2))
      (p,(t:ℂ)):=(analyticAt_const.mul analyticAt_snd).cexp
  exact ((hs.mul hRab).mul analyticAt_const).mul hp

/-- The real restriction is definitionally the actual source,
not a surrogate Cauchy formula with a different normalization. -/
theorem actualEllSymbolLiteralIntegral432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(a b:HistTwo)(p:HistMomentum):
    actualEllSymbol (actualDiagonalHistory steps) row.σfine row.cdfine row.fineRoot p a b=
      ∫ t in (0:ℝ)..1,actualEllComplexIntegrand432 steps row a b (p,(t:ℂ)):=rfl

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualEllComplexIntegrandAnalyticAt432
#print axioms Step17Source.Occupied.HardTwo.actualEllSymbolLiteralIntegral432
