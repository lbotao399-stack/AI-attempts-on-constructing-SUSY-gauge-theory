import XuGap.ActualCenterRealLpMapLinear
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported ENNReal
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (hT:∀ f:C(X,ℂ),‖T f‖≤‖f‖)
 (w:ℕ→H) (hw:DenseRange w) (v:H) (i0:ℕ) (hi0:w i0=v)
local notation "μ" => actualCenterScalarMeasure T v
def actualCenterSimpleSpan:Submodule ℂ H:=
  Submodule.span ℂ (range (fun A:{A:Set X // MeasurableSet A}=>actualCenterProjection T hT w hw A v))
include hi0 in
theorem actualCenterRealSimpleDensity (f:C_c(X,ℝ)):
    T (actualCenterRealContinuous f) v ∈ (actualCenterSimpleSpan T hT w hw v).topologicalClosure:=by
  letI:Measure.Regular μ:=by dsimp [actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
  letI:IsFiniteMeasure μ:=inferInstance
  obtain ⟨L,hiso,hRead⟩:=actualCenterRealLpMap_linear T v
  let C:=(actualCenterSimpleSpan T hT w hw v).topologicalClosure
  have hProj (A:Set X) (hA:MeasurableSet A):
      L ((actualCenterIndicator_memLp μ A hA).toLp (actualCenterIndicator A))=
      actualCenterProjection T hT w hw A v:=by
    let P:=actualCenterProjectionData T hT w hw A hA
    have hL2:=P.L2read i0
    rw [hi0] at hL2
    have ht:=actualCenterApproxLp T v A hA P.approx hL2
    have hL:=hiso.continuous.continuousAt.tendsto.comp ht
    have hp:=P.strong v
    simp_rw [Function.comp_def,hRead] at hL
    rw [actualCenterProjection_read T hT w hw A hA]
    exact tendsto_nhds_unique hL hp
  have hAll(g:Lp ℝ 2 μ):L g∈C:=by
    refine Lp.induction (by norm_num:(2:ENNReal)≠∞) (fun g:Lp ℝ 2 μ=>L g∈C) ?_ ?_ ?_ g
    · intro c A hA hμA
      have he: (Lp.simpleFunc.indicatorConst 2 hA hμA.ne c:Lp ℝ 2 μ)=
          c•(actualCenterIndicator_memLp μ A hA).toLp (actualCenterIndicator A):=by
        rw [Lp.simpleFunc.coe_indicatorConst]
        apply Lp.ext
        filter_upwards [(indicatorConstLp_coeFn (p:=2) (hs:=hA) (hμs:=hμA.ne) (c:=c)),
          Lp.coeFn_smul c ((actualCenterIndicator_memLp μ A hA).toLp (actualCenterIndicator A)),
          MemLp.coeFn_toLp (actualCenterIndicator_memLp μ A hA)] with x h1 h2 h3
        rw [h1,h2]
        change A.indicator (fun _=>c) x=c•((actualCenterIndicator_memLp μ A hA).toLp (actualCenterIndicator A)) x
        rw [h3]
        by_cases hx:x∈A <;> simp [actualCenterIndicator,hx]
      rw [he,map_smul,hProj A hA,RCLike.real_smul_eq_coe_smul (K:=ℂ)]
      apply C.smul_mem
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨A,hA⟩,rfl⟩)
    · intro a b ha hb _ h1 h2
      rw [map_add]
      exact C.add_mem h1 h2
    · exact (actualCenterSimpleSpan T hT w hw v).isClosed_topologicalClosure.preimage hiso.continuous
  rw [←hRead f]
  exact hAll _
#print axioms XuGap.actualCenterRealSimpleDensity
end XuGap
