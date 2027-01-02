import ActualOldOrdinaryOriginalStageJointThreshold432
noncomputable section
namespace Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalBudget432
open scoped ENNReal
set_option maxHeartbeats 400000
theorem actualStageRateThreshold432 (L m:ℕ)(hL:0<L)(B σ ηA K Acap:ℝ)
    (hB:0≤B)(hσ:0<σ)(hηA:0<ηA)(hK:0≤K):
    ∃a ε:ℝ,0<a ∧ 8*a≤σ/2 ∧ 8*a*(L:ℝ)≤σ/2 ∧
      4*a≤ηA/(2*(L:ℝ)^3) ∧ 0<ε ∧ ε≤1 ∧
      12*ENNReal.ofReal (8*K*ε*B^2)*(ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ))^2≤(2:ℝ≥0∞)⁻¹ ∧
      ∀d:ℝ,∀z:ℂ,d≤ε→‖z‖≤ε→
      let S:=stageColumn L m a ε
      let P:=stageBand B σ K ε ε ε 2 36
      let H:=stageBand B σ K d ε ε (4*(L:ℝ)) (36*(L:ℝ)^2)
      let A:=stageCorrector L Acap
      let Bs:=stat P.raw P.group (ENNReal.ofReal ε)
      (product a ε S P Bs H A z 0).group≤(2:ℝ≥0∞)⁻¹:=by
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  have hL1:1≤(L:ℝ):=by exact_mod_cast (show 1≤L by omega)
  let a:=min (σ/(16*(L:ℝ))) (ηA/(8*(L:ℝ)^3))
  have ha:0<a:=lt_min (by positivity) (by positivity)
  have hb: a≤σ/(16*(L:ℝ)):=min_le_left _ _
  have hC:8*a*(L:ℝ)≤σ/2:=by
    have h:= (le_div_iff₀ (show 0<16*(L:ℝ) by positivity)).mp hb
    calc 8*a*(L:ℝ) = (a*(16*(L:ℝ)))/2 := by ring
         _ ≤ σ/2 := div_le_div_of_nonneg_right h (by norm_num)
  have hF:8*a≤σ/2:=(by nlinarith [mul_le_mul_of_nonneg_left hL1 (show 0≤8*a by positivity)] : 8*a≤8*a*(L:ℝ)).trans hC
  have hd: a≤ηA/(8*(L:ℝ)^3):=min_le_right _ _
  have hA:4*a≤ηA/(2*(L:ℝ)^3):=by
    apply (le_div_iff₀ (show 0<2*(L:ℝ)^3 by positivity)).2
    have h: a*(8*(L:ℝ)^3)≤ηA:=(le_div_iff₀ (by positivity)).mp hd
    calc 4*a*(2*(L:ℝ)^3)=a*(8*(L:ℝ)^3):=by ring
         _≤ηA:=h
  obtain ⟨ε,he,he1,hSmall,hHalf⟩:=actualStageJointThreshold432 L m a B σ K Acap hB hK
  exact ⟨a,ε,ha,hF,hC,hA,he,he1,hSmall,hHalf⟩
end Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalBudget432
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalBudget432.actualStageRateThreshold432
