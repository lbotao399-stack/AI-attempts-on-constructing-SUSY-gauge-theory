import ActualOldOrdinaryOriginalBandLeafMass432
/-! Actual integer displacement+all ordered paths shell prices, no
period-dependent cardinal or arbitrary leaf mass callback. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators ENNReal
set_option maxHeartbeats 1400000

def actualOldOrdinaryBandShell432 (σ:ℝ)(d:LiftVector):ℝ:=
  (1+(actualOrdinaryEllCoverLength432 d:ℝ))^2*Real.exp (-(σ/2)*(actualOrdinaryEllCoverLength432 d:ℝ))
def actualOldOrdinaryBandShellMass432(σ:ℝ):ℝ:=∑'d:LiftVector,actualOldOrdinaryBandShell432 σ d
theorem actualOldOrdinaryBandShellNonneg432(σ:ℝ)(d:LiftVector):0≤actualOldOrdinaryBandShell432 σ d:=by unfold actualOldOrdinaryBandShell432;positivity

theorem actualOldOrdinaryBandShellTsum432(σ:ℝ)(hσ:0<σ):
    (∑'p:ActualOldOrdinaryBandPath432,ENNReal.ofReal (actualOldOrdinaryBandShell432 σ p.1))=
      24*ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ):=by
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype,Finset.sum_const,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  rw [ENNReal.tsum_mul_left,←ENNReal.ofReal_tsum_of_nonneg (actualOldOrdinaryBandShellNonneg432 σ)
    (actualOldOrdinaryEndShellMoment432 (σ/2) (by positivity))]
  rfl

theorem actualOldOrdinaryBandTransportEnvelopeMass432(B σ:ℝ)(hB:0≤B)(hσ:0<σ):
    (∑'p:ActualOldOrdinaryBandPath432,ENNReal.ofReal (actualOldOrdinaryBandTransportEnvelope432 B σ p))≤
      ENNReal.ofReal B*ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ):=by
  calc
    _≤∑'p:ActualOldOrdinaryBandPath432,ENNReal.ofReal (B/24)*ENNReal.ofReal (actualOldOrdinaryBandShell432 σ p.1):=by
      apply ENNReal.tsum_le_tsum
      intro p
      rw [←ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      unfold actualOldOrdinaryBandTransportEnvelope432 actualOldOrdinaryBandShell432
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h:1≤(1+(actualOrdinaryEllCoverLength432 p.1:ℝ))^2:=by nlinarith [show 0≤(actualOrdinaryEllCoverLength432 p.1:ℝ) by positivity]
      simpa using mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
    _=_:=by
      rw [ENNReal.tsum_mul_left,actualOldOrdinaryBandShellTsum432 σ hσ,←mul_assoc,
        show (24:ℝ≥0∞)=ENNReal.ofReal (24:ℝ) by norm_num,←ENNReal.ofReal_mul (by positivity)]
      congr 1
      norm_num

theorem actualOldOrdinaryBandErrorEnvelopeMass432(B σ η K:ℝ)(hB:0≤B)(hσ:0<σ)(hη:0≤η)(hK:0≤K):
    (∑'p:ActualOldOrdinaryTwoBandPaths432×Fin 4,ENNReal.ofReal (actualOldOrdinaryBandErrorEnvelope432 B σ η K p))=
      ENNReal.ofReal (8*K*η*B^2)*(ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ))^2:=by
  let A:=ENNReal.ofReal (B^2/(24:ℝ)^2*2*K*η)
  let F:=fun p:ActualOldOrdinaryBandPath432=>ENNReal.ofReal (actualOldOrdinaryBandShell432 σ p.1)
  have he(p:ActualOldOrdinaryTwoBandPaths432×Fin 4):
      ENNReal.ofReal (actualOldOrdinaryBandErrorEnvelope432 B σ η K p)=A*F p.1.1*F p.1.2:=by
    unfold actualOldOrdinaryBandErrorEnvelope432 A F actualOldOrdinaryBandShell432
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
  simp_rw [he]
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype,Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_mul_left]
  norm_num
  change 4*(A*(∑'p,F p)*(∑'p,F p))=_
  rw [show (∑'p,F p)=24*ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ) from actualOldOrdinaryBandShellTsum432 σ hσ]
  have hA:4*A*24*24=ENNReal.ofReal (8*K*η*B^2):=by
    unfold A
    rw [show (4:ℝ≥0∞)=ENNReal.ofReal (4:ℝ) by norm_num,show (24:ℝ≥0∞)=ENNReal.ofReal (24:ℝ) by norm_num,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [←hA,pow_two]
  ac_rfl
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryBandShellTsum432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryBandTransportEnvelopeMass432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryBandErrorEnvelopeMass432
