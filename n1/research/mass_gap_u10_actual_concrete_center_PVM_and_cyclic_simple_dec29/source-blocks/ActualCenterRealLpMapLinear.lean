import XuGap.ActualCenterRealLpMap
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (v:H)
local notation "μ" => actualCenterScalarMeasure T v
theorem actualCenterRealLpMap_linear:
    letI:Measure.Regular μ:=by dsimp [actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
    ∃ L:Lp ℝ 2 μ→ₗ[ℝ]H,Isometry L∧∀ f:C_c(X,ℝ),L (actualCenterRealToLp μ f)=T (actualCenterRealContinuous f) v:=by
  letI:Measure.Regular μ:=by dsimp [actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
  obtain ⟨L,hL,hRead⟩:=actualCenterRealLpMap_exists T v
  let J:=actualCenterRealToLp μ
  have hD:DenseRange J:=actualCenterRealToLp_denseRange μ
  have hc:=hL.continuous
  have hAdd:∀ x y,L (x+y)=L x+L y:=by
    intro x y
    refine hD.induction_on x ?_ ?_
    · exact isClosed_eq (hc.comp (continuous_id.add continuous_const)) (hc.add continuous_const)
    · intro a
      refine hD.induction_on y ?_ ?_
      · exact isClosed_eq (hc.comp (continuous_const.add continuous_id)) (continuous_const.add hc)
      · intro b
        have he:J (a+b)=J a+J b:=MemLp.toLp_add (actualCenterRealMemLp μ a) (actualCenterRealMemLp μ b)
        rw [←he,hRead,hRead,hRead,actualCenterRealContinuous_add,map_add,ContinuousLinearMap.add_apply]
  have hSmul:∀ (z:ℝ) x,L (z•x)=z•L x:=by
    intro z x
    refine hD.induction_on x ?_ ?_
    · exact isClosed_eq (hc.comp (continuous_const.smul continuous_id)) (continuous_const.smul hc)
    · intro a
      have he:J (z•a)=z•J a:=MemLp.toLp_const_smul z (actualCenterRealMemLp μ a)
      rw [←he,hRead,hRead,actualCenterRealContinuous_smul,map_smul,ContinuousLinearMap.smul_apply,
        RCLike.real_smul_eq_coe_smul (K:=ℂ)]
      rfl
  exact ⟨⟨⟨L,hAdd⟩,hSmul⟩,hL,hRead⟩
#print axioms XuGap.actualCenterRealLpMap_linear
end XuGap
