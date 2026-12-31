import ActualModifiedHistoryMetricRealPositive432
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! Fixed actual admitted history: literal positive real H/modified H
are analytic on a uniform positive complex BOX around the full
physical real momentum cube, by compactness. No false global
complex periodicity of principal split. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators Matrix Topology

def actualHistoryRealEmbed432 (x:Fin 4→ℝ):HistMomentum:=fun i=>(x i:ℂ)

def actualHistoryRealCompact432 (r:ℝ):Set HistMomentum:=
  actualHistoryRealEmbed432 '' Set.Icc (fun _ : Fin 4=>-r) (fun _=>r)

def actualHistoryRealProjection432 (p:HistMomentum):HistMomentum:=
  actualHistoryRealEmbed432 (fun i=>(p i).re)

def actualHistoryComplexBox432 (w:ℝ):Set HistMomentum:=
  {p|∀i,|(p i).re|<Real.pi+w ∧ |(p i).im|<w}

theorem actualHistoryRealEmbedContinuous432:Continuous actualHistoryRealEmbed432:=by
  apply continuous_pi
  intro i
  exact Complex.continuous_ofReal.comp (continuous_apply i)

theorem actualHistoryRealCompactIsCompact432 (r:ℝ):
    IsCompact (actualHistoryRealCompact432 r):=
  isCompact_Icc.image actualHistoryRealEmbedContinuous432

theorem actualHistoryRealCompactInsideCube432
    (p:HistMomentum)(hp:p∈actualHistoryRealCompact432 (3*Real.pi/2)):
    ActualHistoryRealCube432 p:=by
  obtain ⟨x,hx,rfl⟩:=hp
  intro i
  constructor
  · simp [actualHistoryRealEmbed432]
  · have hi:|x i|≤3*Real.pi/2:=abs_le.mpr ⟨hx.1 i,hx.2 i⟩
    simpa [actualHistoryRealEmbed432] using hi.trans_lt (by linarith [Real.pi_pos] :
      3*Real.pi/2<2*Real.pi)

theorem actualHistoryRealProjectionDistance432
    (p:HistMomentum)(i:Fin 4):
    dist (p i) (actualHistoryRealProjection432 p i)=|(p i).im|:=by
  rw [dist_eq_norm]
  have h:p i-actualHistoryRealProjection432 p i=((p i).im:ℂ)*Complex.I:=by
    apply Complex.ext <;> simp [actualHistoryRealProjection432,actualHistoryRealEmbed432,
      Complex.mul_re,Complex.mul_im]
  rw [h,norm_mul,Complex.norm_real,Complex.norm_I,mul_one]

/-- Compact open-neighborhood receiver on the true physical
enlarged real cube. This is the exact source of a BOX strip,
not extension of the literal native formula to all real p. -/
theorem actualHistoryComplexBoxFromRealOpen432
    (U:Set HistMomentum)(hU:IsOpen U)
    (hreal:actualHistoryRealCompact432 (3*Real.pi/2)⊆U):
    ∃w:ℝ,0<w∧actualHistoryComplexBox432 w⊆U:=by
  obtain ⟨ε,hε,hth⟩:=
    (actualHistoryRealCompactIsCompact432 (3*Real.pi/2)).exists_thickening_subset_open hU hreal
  let w:=min ε (Real.pi/4)
  have hw:0<w:=lt_min hε (by positivity)
  refine ⟨w,hw,?_⟩
  intro p hp
  apply hth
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
  apply Metric.mem_thickening_iff.mpr
  refine ⟨actualHistoryRealProjection432 p,hproj,?_⟩
  apply (dist_pi_lt_iff hε).mpr
  intro i
  rw [actualHistoryRealProjectionDistance432]
  exact (hp i).2.trans_le (min_le_left _ _)

/-- Genuine actual modified metric holomorphic on a positive
box-width. This uses actual real positivity and finite history
proved previously, no input arbitrary holomorphic H matrix. -/
theorem actualModifiedHistoryMetricAnalyticBox432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀step∈steps,1<step.L)
    (hκ:∀step∈steps,0<step.κ)(σ:ℝ)(hσ:0≤σ):
    ∃w:ℝ,0<w∧∀p∈actualHistoryComplexBox432 w,
      AnalyticAt ℂ (actualModifiedH (actualDiagonalHistory steps) σ) p:=by
  let U:={p:HistMomentum|AnalyticAt ℂ (actualModifiedH (actualDiagonalHistory steps) σ) p}
  have hU:IsOpen U:=isOpen_analyticAt
  have hreal:actualHistoryRealCompact432 (3*Real.pi/2)⊆U:=by
    intro p hp
    exact actualModifiedHistoryHAnalyticAtReal432 steps hL hκ σ hσ p
      (actualHistoryRealCompactInsideCube432 p hp)
  exact actualHistoryComplexBoxFromRealOpen432 U hU hreal

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualModifiedHistoryMetricAnalyticBox432
