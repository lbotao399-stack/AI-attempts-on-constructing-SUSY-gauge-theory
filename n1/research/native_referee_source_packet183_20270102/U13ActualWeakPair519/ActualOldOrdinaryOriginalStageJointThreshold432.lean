import ActualOldOrdinaryOriginalStageSmallBudget432
noncomputable section
namespace Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalBudget432
open scoped ENNReal
set_option maxHeartbeats 500000

def stageSignSlope (B σ K:ℝ):ℝ≥0∞ :=
  12*ENNReal.ofReal (8*K*B^2)*(ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ))^2

theorem stageSignSlopeFinite (B σ K:ℝ):stageSignSlope B σ K≠∞:=by
  unfold stageSignSlope;finiteness

theorem stageSignSlopeEq (B σ K ε:ℝ)(hK:0≤K):
    12*ENNReal.ofReal (8*K*ε*B^2)*(ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ))^2=
      stageSignSlope B σ K*ENNReal.ofReal ε:=by
  have hE:ENNReal.ofReal (8*K*ε*B^2)=ENNReal.ofReal (8*K*B^2)*ENNReal.ofReal ε:=by
    rw [←ENNReal.ofReal_mul (by positivity)];congr 1;ring
  rw [hE];unfold stageSignSlope;ac_rfl

theorem actualStageJointThreshold432 (L m:ℕ)(a B σ K Acap:ℝ)(hB:0≤B)(hK:0≤K):
    ∃ε:ℝ, 0<ε ∧ ε≤1 ∧
      12*ENNReal.ofReal (8*K*ε*B^2)*(ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ))^2≤(2:ℝ≥0∞)⁻¹ ∧
      ∀d:ℝ,∀z:ℂ,d≤ε→‖z‖≤ε→
      let S:=stageColumn L m a ε
      let P:=stageBand B σ K ε ε ε 2 36
      let H:=stageBand B σ K d ε ε (4*(L:ℝ)) (36*(L:ℝ)^2)
      let A:=stageCorrector L Acap
      let Bstat:=stat P.raw P.group (ENNReal.ofReal ε)
      (product a ε S P Bstat H A z 0).group≤(2:ℝ≥0∞)⁻¹:=by
  obtain ⟨e1,he1,h1,hprod⟩:=actualStageThreshold432 L m a B σ K Acap
  obtain ⟨e2,he2,h2,hsign⟩:=finiteSlopeHalf _ (stageSignSlopeFinite B σ K)
  let ε:=min e1 e2
  have he:0<ε:=lt_min he1 he2
  have hle1:ε≤e1:=min_le_left _ _
  have hle2:ε≤e2:=min_le_right _ _
  have hε:ε≤1:=hle1.trans h1
  refine ⟨ε,he,hε,?_,?_⟩
  · rw [stageSignSlopeEq B σ K ε hK]
    exact (mul_le_mul_left' (ENNReal.ofReal_le_ofReal hle2) _).trans hsign
  · intro d z hd hz S P H A Bstat
    have hj:=actualStageProductLinear432 L m a B σ K d ε Acap z hB hK hd hε hz
    refine hj.2.trans ?_
    exact (mul_le_mul_left' (ENNReal.ofReal_le_ofReal hle1) _).trans hprod
end Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalBudget432
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalBudget432.actualStageJointThreshold432
