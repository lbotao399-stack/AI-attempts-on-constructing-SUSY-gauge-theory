import ActualOldNativeDetBothTailHalfReserve432
import ActualOldNativeRatioHalfCanonicalRadius432
/-! Same true fixed physical M0=B+2, stage constants m,ρ,L.
One radius pays shifted and unshifted determinant half series. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeInverseShell851
open XuGap.ActualResolventExponential851 XuGap.ActualGeneratedSeedGeometry851
theorem actualOldNativeDetBothTailCanonicalRadius432(L:ℕ)
    (m ρ B:ℝ)(hm:0<m)(hm1:m≤1)(hρ:0<ρ)(hB:0≤B):
    ∃r0:ℝ,200≤r0∧∀r:ℝ,r0≤r→
      let M0:=B+2
      let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
      let KR:=splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
      let K:=M0⁻¹*KR
      let σ:=min (ρ/2) (γ/4)
      let ε:=Real.exp (-σ*(r/25))*(B*K)
      let KE:=Real.exp (-σ*(r/25))*B*KR
      let S:=actualOldNativeRatioHalfShell432 L (σ/4)
      K*ε≤1/(2*M0)∧Real.sqrt (B*(K*ε))*S≤1/2∧Real.sqrt (KE/M0)*S≤1/2:=by
  let M0:=B+2
  have hMp:0<M0:=by dsimp [M0];linarith
  have hM:m<M0:=by dsimp [M0];linarith
  have hW:1≤1+B/M0:=by linarith [div_nonneg hB hMp.le]
  have hq:0<(M0-m)/M0:=div_pos (by linarith) hMp
  have hql:(M0-m)/M0<1:=(div_lt_iff₀ hMp).mpr (by linarith)
  let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
  let KR:=splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
  let σ:=min (ρ/2) (γ/4)
  let S:=actualOldNativeRatioHalfShell432 L (σ/4)
  have hγ:0<γ:=actualSplitRatePositive _ _ _ hρ hW hq hql
  have hKR:0≤KR:=by
    have hShell:0≤actualOldNativeInverseShellCap432 L γ:=by
      unfold actualOldNativeInverseShellCap432
      apply mul_nonneg (Real.exp_nonneg _)
      unfold nativeShellConstant
      exact tsum_nonneg (fun _=>by positivity)
    dsimp [KR,splitConstant,splitAlpha]
    have hl:0≤Real.log (1+B/M0):=Real.log_nonneg hW
    positivity
  have hS:0≤S:=by
    unfold S actualOldNativeRatioHalfShell432
    apply mul_nonneg (Real.exp_nonneg _)
    unfold nativeShellConstant
    exact tsum_nonneg (fun _=>by positivity)
  exact actualOldNativeDetBothTailHalfReserve432 M0 ρ γ B KR S hMp hρ hγ hB hKR hS
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetBothTailCanonicalRadius432
