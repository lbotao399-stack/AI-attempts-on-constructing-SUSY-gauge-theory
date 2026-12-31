import ActualModifiedHistoryMetricCompactBox432
import Mathlib.Topology.MetricSpace.Thickening

/-! True fixed actual contour parameter uniformly over [0,1].
Compact thickening extends actual real resolvent nonsingularity
into a smaller physical BOX, no global principal split claim.
The real determinant safety is the literal original chosen
positive root interval, not arbitrary contour existence. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators Matrix Topology

def actualEllContourPoint432 (row:ActualOrdinaryRowConstants)(t:ℝ):ℂ:=
  (((row.fineRoot.lower+row.fineRoot.upper)/2:ℝ):ℂ)+
    ((row.fineRoot.upper/2:ℝ):ℂ)*Complex.exp ((2*Real.pi:ℂ)*Complex.I*(t:ℂ))

def actualEllContourMatrix432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (p:HistMomentum)(t:ℝ):Matrix HistTwo HistTwo ℂ:=
  actualEllContourPoint432 row t • (1:Matrix HistTwo HistTwo ℂ)-
    (actualModifiedH (actualDiagonalHistory steps) row.σfine p-(row.cdfine:ℂ) • 1)

/-- Literal physical real root spectral interval's determinant
consequence, not an independently selected matrix. -/
def ActualEllRealContourDetSafe432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants):Prop:=
  ∀p∈actualHistoryRealCompact432 (3*Real.pi/2),
    ∀t∈Set.Icc (0:ℝ) 1,(actualEllContourMatrix432 steps row p t).det≠0

/-- Compact parameter fibre version of actual real-box extension. -/
theorem actualHistoryComplexBoxFiberFromRealOpen432
    (U:Set (HistMomentum×ℝ))(hU:IsOpen U)
    (hreal:actualHistoryRealCompact432 (3*Real.pi/2) ×ˢ Set.Icc (0:ℝ) 1⊆U):
    ∃w:ℝ,0<w∧∀p∈actualHistoryComplexBox432 w,∀t∈Set.Icc (0:ℝ) 1,(p,t)∈U:=by
  have hk:IsCompact (actualHistoryRealCompact432 (3*Real.pi/2) ×ˢ Set.Icc (0:ℝ) 1):=
    (actualHistoryRealCompactIsCompact432 _).prod isCompact_Icc
  obtain ⟨ε,hε,hth⟩:=hk.exists_thickening_subset_open hU hreal
  let w:=min ε (Real.pi/4)
  have hw:0<w:=lt_min hε (by positivity)
  refine ⟨w,hw,?_⟩
  intro p hp t ht
  have hproj:actualHistoryRealProjection432 p∈actualHistoryRealCompact432 (3*Real.pi/2):=by
    refine ⟨fun i=>(p i).re,?_,rfl⟩
    constructor
    · intro i
      have hi:|(p i).re|<Real.pi+w:=(hp i).1
      have hw2:w≤Real.pi/4:=min_le_right _ _
      linarith [(abs_lt.mp hi).1,Real.pi_pos]
    · intro i
      have hi:|(p i).re|<Real.pi+w:=(hp i).1
      have hw2:w≤Real.pi/4:=min_le_right _ _
      linarith [(abs_lt.mp hi).2,Real.pi_pos]
  have hpdist:dist p (actualHistoryRealProjection432 p)<ε:=by
    apply (dist_pi_lt_iff hε).mpr
    intro i
    rw [actualHistoryRealProjectionDistance432]
    exact (hp i).2.trans_le (min_le_left _ _)
  apply hth
  apply Metric.mem_thickening_iff.mpr
  refine ⟨(actualHistoryRealProjection432 p,t),⟨hproj,ht⟩,?_⟩
  simpa [Prod.dist_eq] using max_lt hpdist hε

theorem actualEllContourPointContinuous432 (row:ActualOrdinaryRowConstants):
    Continuous (actualEllContourPoint432 row):=by
  unfold actualEllContourPoint432
  fun_prop

/-- Actual contour matrix determinant continuous at any point at
which actual modified metric is analytic. -/
theorem actualEllContourDetContinuousAt432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (p:HistMomentum)(t:ℝ)
    (hH:AnalyticAt ℂ (actualModifiedH (actualDiagonalHistory steps) row.σfine) p):
    ContinuousAt (fun pt:HistMomentum×ℝ=>(actualEllContourMatrix432 steps row pt.1 pt.2).det)
      (p,t):=by
  apply Matrix.continuous_det.continuousAt.comp
  unfold actualEllContourMatrix432
  exact (((actualEllContourPointContinuous432 row).continuousAt.comp continuousAt_snd).smul
      continuousAt_const).sub ((hH.continuousAt.comp continuousAt_fst).sub continuousAt_const)

/-- One common physical box where literal actual modifier is
analytic and every true fixed-contour resolvent nonsingular. -/
theorem actualEllContourCompactNonzero432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀step∈steps,1<step.L)
    (hκ:∀step∈steps,0<step.κ)(row:ActualOrdinaryRowConstants)(hσ:0≤row.σfine)
    (hReal:ActualEllRealContourDetSafe432 steps row):
    ∃w:ℝ,0<w∧∀p∈actualHistoryComplexBox432 w,
      AnalyticAt ℂ (actualModifiedH (actualDiagonalHistory steps) row.σfine) p∧
      ∀t∈Set.Icc (0:ℝ) 1,(actualEllContourMatrix432 steps row p t).det≠0:=by
  let U:={pt:HistMomentum×ℝ|
      AnalyticAt ℂ (actualModifiedH (actualDiagonalHistory steps) row.σfine) pt.1 ∧
      (actualEllContourMatrix432 steps row pt.1 pt.2).det≠0}
  have hU:IsOpen U:=by
    apply isOpen_iff_mem_nhds.mpr
    intro pt hpt
    have h1:∀ᶠ q in 𝓝 pt,
      AnalyticAt ℂ (actualModifiedH (actualDiagonalHistory steps) row.σfine) q.1:=
      ((isOpen_analyticAt.preimage continuous_fst).mem_nhds hpt.1)
    have h2:∀ᶠ q in 𝓝 pt,(actualEllContourMatrix432 steps row q.1 q.2).det≠0:=
      (actualEllContourDetContinuousAt432 steps row pt.1 pt.2 hpt.1).eventually_ne hpt.2
    exact h1.and h2
  have hreal:actualHistoryRealCompact432 (3*Real.pi/2) ×ˢ Set.Icc (0:ℝ) 1⊆U:=by
    intro pt hp
    exact ⟨actualModifiedHistoryHAnalyticAtReal432 steps hL hκ row.σfine hσ pt.1
      (actualHistoryRealCompactInsideCube432 _ hp.1),hReal _ hp.1 _ hp.2⟩
  obtain ⟨w,hw,hBox⟩:=actualHistoryComplexBoxFiberFromRealOpen432 U hU hreal
  refine ⟨w,hw,?_⟩
  intro p hp
  exact ⟨(hBox p hp 0 (by simp)).1,fun t ht=>(hBox p hp t ht).2⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualEllContourCompactNonzero432
