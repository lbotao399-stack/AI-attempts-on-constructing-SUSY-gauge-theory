import ActualOldNativeDetPhysicalRareCoverReserve432
import ActualOldNativeDetCanonicalAllReserves432
/-! True original determinant rare-stage cutoff fixed from the same
actual selected weighted constants before any period or field. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeInverseShell851 XuGap.ActualResolventExponential851 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
theorem actualOldNativeDetPhysicalCanonicalRareStage432 (L:ℕ)(m ρ B α Cb:ℝ)
    (hm:0<m)(hm1:m≤1)(hρ:0<ρ)(hB:0≤B)(hα:0≤α)(hCb:0≤Cb):
    let M0:=B+2
    let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
    let KR:=splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
    let K:=M0⁻¹*KR
    let σ:=min (ρ/2) (γ/4)
    let Sh:=actualOldNativeRatioHalfShell432 L (σ/4)
    ∃r0:ℝ,200≤r0∧∀r:ℝ,r0≤r→∀b:ℕ,(b:ℝ)≤Cb*(1+r)→
      let ε:=Real.exp (-σ*(r/25))*(B*K)
      let KE:=Real.exp (-σ*(r/25))*B*KR
      let W0:=Real.sqrt (KR*KE/M0)*Sh
      let δW:=Real.sqrt (KE/M0)*Sh
      let C0:=Real.sqrt (B*(K*ε))
      let δC:=C0*Sh
      let J0:=(((2*b+1)^4*(12*L^4):ℕ):ℝ)*Sh
      δW*Real.exp α≤1/2∧δC*Real.exp α≤1/2∧
      4*J0*W0*Real.exp (3*α)+2*J0*C0*Real.exp (2*α)≤Real.exp (-σ*r/100):=by
  intro M0 γ KR K σ Sh
  have hMp:0<M0:=by dsimp [M0];linarith
  have hM:m<M0:=by dsimp [M0];linarith
  have hW:1≤1+B/M0:=by linarith [div_nonneg hB hMp.le]
  have hq:0<(M0-m)/M0:=div_pos (by linarith) hMp
  have hql:(M0-m)/M0<1:=(div_lt_iff₀ hMp).mpr (by linarith)
  have hγ:0<γ:=actualSplitRatePositive _ _ _ hρ hW hq hql
  have hσ:0<σ:=lt_min (by linarith) (by linarith)
  have hKR:0≤KR:=by
    have hSh:0≤actualOldNativeInverseShellCap432 L γ:=by
      unfold actualOldNativeInverseShellCap432
      exact mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun _=>by positivity)
    dsimp [KR,splitConstant,splitAlpha]
    have hl:0≤Real.log (1+B/M0):=Real.log_nonneg hW
    positivity
  have hK:0≤K:=by dsimp [K];positivity
  have hSh:0≤Sh:=by
    unfold Sh actualOldNativeRatioHalfShell432
    exact mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun _=>by positivity)
  exact actualOldNativeDetPhysicalRareCoverReserve432 L B KR K M0 Sh σ α Cb hB hKR hK hMp hSh hσ hα hCb
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetPhysicalCanonicalRareStage432
