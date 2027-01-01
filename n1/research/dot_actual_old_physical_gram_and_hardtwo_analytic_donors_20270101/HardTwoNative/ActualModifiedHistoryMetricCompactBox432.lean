import ActualModifiedHistoryMetricRealPositive432
import ActualHistoryCompactBoxCore432
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! Fixed actual admitted history: literal positive real H/modified H
are analytic on a uniform positive complex BOX around the full
physical real momentum cube, by compactness. No false global
complex periodicity of principal split. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators Matrix Topology Matrix.Norms.Elementwise

theorem actualModifiedHistoryMetricAnalyticBox432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀step∈steps,1<step.L)
    (hκ:∀step∈steps,0<step.κ)(σ:ℝ)(hσ:0≤σ):
    ∃w:ℝ,0<w∧∀p∈actualHistoryComplexBox432 w,
      AnalyticAt ℂ (actualModifiedH (actualDiagonalHistory steps) σ) p:=by
  let U:={p:HistMomentum|AnalyticAt ℂ (actualModifiedH (actualDiagonalHistory steps) σ) p}
  have hU:IsOpen U:=isOpen_analyticAt ℂ _
  have hreal:actualHistoryRealCompact432 (3*Real.pi/2)⊆U:=by
    intro p hp
    exact actualModifiedHistoryHAnalyticAtReal432 steps hL hκ σ hσ p
      (actualHistoryRealCompactInsideCube432 p hp)
  exact actualHistoryComplexBoxFromRealOpen432 U hU hreal

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualModifiedHistoryMetricAnalyticBox432
