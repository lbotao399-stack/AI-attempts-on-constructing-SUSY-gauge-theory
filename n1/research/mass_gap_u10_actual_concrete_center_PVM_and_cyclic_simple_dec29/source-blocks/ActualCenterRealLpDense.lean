import XuGap.ActualCenterRealReadNorm
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported InnerProductSpace
namespace XuGap
variable {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  (μ:Measure X) [Measure.Regular μ]

theorem actualCenterRealToLp_denseRange : DenseRange (actualCenterRealToLp μ):=by
  rw [Metric.denseRange_iff]
  intro g ε hε
  obtain ⟨f,hSupport,hDist,hCont,hMem⟩:=
    (Lp.memLp g).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num: (2:ENNReal)≠⊤)
      (ENNReal.ofReal_ne_zero_iff.mpr (by linarith:0<ε/2))
  let c:C_c(X,ℝ):=⟨⟨f,hCont⟩,hSupport⟩
  refine ⟨c,?_⟩
  have he:edist g (actualCenterRealToLp μ c)≤ENNReal.ofReal (ε/2):=by
    unfold actualCenterRealToLp
    rw [←Lp.toLp_coeFn g (Lp.memLp g),Lp.edist_toLp_toLp]
    exact hDist
  have hh:edist g (actualCenterRealToLp μ c)<ENNReal.ofReal ε:=
    he.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith:0<ε)).2 (by linarith))
  rw [edist_dist,ENNReal.ofReal_lt_ofReal_iff hε] at hh
  simpa [dist_comm] using hh
#print axioms XuGap.actualCenterRealToLp_denseRange
end XuGap
