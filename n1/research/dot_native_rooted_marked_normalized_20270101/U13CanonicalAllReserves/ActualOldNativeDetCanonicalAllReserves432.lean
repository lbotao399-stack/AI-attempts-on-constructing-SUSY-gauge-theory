import ActualOldNativeDetBothTailCanonicalRadius432
import ActualOldNativeDetHalfReserveNormSmall432
import ActualOldNativeDetPhysicalShellOne432
/-! Same common physical fixed-stage radius also pays strict
operator norm reserves required by both signed identities. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeInverseShell851 XuGap.ActualResolventExponential851 XuGap.ActualGeneratedSeedGeometry851
theorem actualOldNativeDetCanonicalAllReserves432(N M:ℕ+)(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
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
      K*ε≤1/(2*M0)∧Real.sqrt (B*(K*ε))*S≤1/2∧Real.sqrt (KE/M0)*S≤1/2∧
        B*(K*ε)<1∧KE/M0<1:=by
  let M0:=B+2
  have hMp:0<M0:=by dsimp [M0];linarith
  have hM:m<M0:=by dsimp [M0];linarith
  have hW:1≤1+B/M0:=by linarith [div_nonneg hB hMp.le]
  have hq:0<(M0-m)/M0:=div_pos (by linarith) hMp
  have hql:(M0-m)/M0<1:=(div_lt_iff₀ hMp).mpr (by linarith)
  let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
  let KR:=splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
  let K:=M0⁻¹*KR
  let σ:=min (ρ/2) (γ/4)
  let S:=actualOldNativeRatioHalfShell432 L (σ/4)
  have hγ:0<γ:=actualSplitRatePositive _ _ _ hρ hW hq hql
  have hσ:0<σ:=lt_min (by linarith) (by linarith)
  have hS:1≤S:=actualOldNativeDetPhysicalShellOne432 N M L hL hNM (σ/4) (by positivity)
  have hKR:0≤KR:=by
    have hSh:0≤actualOldNativeInverseShellCap432 L γ:=by
      unfold actualOldNativeInverseShellCap432
      apply mul_nonneg (Real.exp_nonneg _)
      unfold nativeShellConstant
      exact tsum_nonneg (fun _=>by positivity)
    dsimp [KR,splitConstant,splitAlpha]
    have hl:0≤Real.log (1+B/M0):=Real.log_nonneg hW
    positivity
  have hK:0≤K:=by dsimp [K];positivity
  obtain ⟨r0,hr0,hr⟩:=actualOldNativeDetBothTailCanonicalRadius432 L m ρ B hm hm1 hρ hB
  refine ⟨r0,hr0,?_⟩
  intro r h
  let ε:=Real.exp (-σ*(r/25))*(B*K)
  let KE:=Real.exp (-σ*(r/25))*B*KR
  have hR:K*ε≤1/(2*M0)∧Real.sqrt (B*(K*ε))*S≤1/2∧Real.sqrt (KE/M0)*S≤1/2:=hr r h
  have h1:=actualOldNativeDetHalfReserveNormSmall432 (B*(K*ε)) S (by dsimp [ε];positivity) hS hR.2.1
  have h2:=actualOldNativeDetHalfReserveNormSmall432 (KE/M0) S (by dsimp [KE];positivity) hS hR.2.2
  exact ⟨hR.1,hR.2.1,hR.2.2,by linarith,by linarith⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetCanonicalAllReserves432
