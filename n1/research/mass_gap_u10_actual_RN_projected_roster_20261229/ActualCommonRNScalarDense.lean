import XuGap.ActualCommonRNScalarIndicators
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)

theorem actualRNScalarEval_dense:
    Dense (↑(LinearMap.range (actualRNScalarEval p P)):Set (Lp ℂ 2 (actualCommonCenterMeasure p P))) :=by
  let μ:=actualCommonCenterMeasure p P
  letI:=actualCommonCenterMeasure_probability p P
  let A:=LinearMap.range (actualRNScalarEval p P)
  let C:=A.topologicalClosure
  intro f
  change f∈C
  refine Lp.induction (by norm_num: (2:ℝ≥0∞)≠∞) (fun f:Lp ℂ 2 μ=>f∈C) ?_ ?_ ?_ f
  · intro c s hs hms
    apply Submodule.le_topologicalClosure A
    refine ⟨Finsupp.single ⟨s,hs⟩ c,?_⟩
    rw [actualRNScalarEval,Finsupp.linearCombination_single,Lp.simpleFunc.coe_indicatorConst]
    unfold actualRNScalarIndicator
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c (indicatorConstLp 2 hs hms.ne (1:ℂ)),
      (indicatorConstLp_coeFn (μ:=μ) (p:=2) (hs:=hs) (hμs:=hms.ne) (c:=(1:ℂ))),
      (indicatorConstLp_coeFn (μ:=μ) (p:=2) (hs:=hs) (hμs:=hms.ne) (c:=c))] with l h1 h2 h3
    rw [h1,h3]
    change c•(indicatorConstLp 2 hs hms.ne (1:ℂ) l)=_
    rw [h2]
    by_cases hl:l∈s <;> simp [hl]
  · intro f g hf hg _ h1 h2
    exact C.add_mem h1 h2
  · exact A.isClosed_topologicalClosure

#print axioms XuGap.actualRNScalarEval_dense
end XuGap
