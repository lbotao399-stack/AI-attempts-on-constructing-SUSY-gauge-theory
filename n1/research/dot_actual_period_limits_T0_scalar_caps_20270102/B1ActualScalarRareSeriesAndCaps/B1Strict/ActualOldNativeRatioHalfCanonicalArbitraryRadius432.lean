import ActualOldNativeRatioHalfArbitraryReserve432
import ActualOldNativeCanonicalCovarianceLargeWindow432
/-! Exact fixed-stage radius sufficient for both the original
covariance positivity reserve and actual square-root ratio row/col
price, same inverse constant and physical metric shell. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeInverseShell851
open XuGap.ActualResolventExponential851 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
theorem actualOldNativeRatioHalfCanonicalArbitraryRadius432(L:ℕ)
    (m ρ B τ:ℝ)(hm:0<m)(hm1:m≤1)(hρ:0<ρ)(hB:0≤B)(hτ:0<τ):
    ∃r0:ℝ,200≤r0∧∀r:ℝ,r0≤r→
      let M0:=B+2
      let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
      let K:=M0⁻¹*splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
      let σ:=min (ρ/2) (γ/4)
      let ε:=Real.exp (-σ*(r/25))*(B*K)
      K*ε≤1/(2*M0)∧Real.sqrt (B*(K*ε))*actualOldNativeRatioHalfShell432 L (σ/4)≤τ:=by
  let M0:=B+2
  have hMp:0<M0:=by dsimp [M0];linarith
  have hM:m<M0:=by dsimp [M0];linarith
  have hW:1≤1+B/M0:=by linarith [div_nonneg hB hMp.le]
  have hq:0<(M0-m)/M0:=div_pos (by linarith) hMp
  have hql:(M0-m)/M0<1:=(div_lt_iff₀ hMp).mpr (by linarith)
  let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
  let K:=M0⁻¹*splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
  let σ:=min (ρ/2) (γ/4)
  let S:=actualOldNativeRatioHalfShell432 L (σ/4)
  have hγ:0<γ:=actualSplitRatePositive _ _ _ hρ hW hq hql
  have hK:0≤K:=by
    have hShell:0≤actualOldNativeInverseShellCap432 L γ:=by
      unfold actualOldNativeInverseShellCap432
      apply mul_nonneg (Real.exp_nonneg _)
      unfold nativeShellConstant
      exact tsum_nonneg (fun _=>by positivity)
    dsimp [K,splitConstant,splitAlpha]
    have hl:0≤Real.log (1+B/M0):=Real.log_nonneg hW
    positivity
  have hS:0≤S:=by
    unfold S actualOldNativeRatioHalfShell432
    apply mul_nonneg (Real.exp_nonneg _)
    unfold nativeShellConstant
    exact tsum_nonneg (fun _=>by positivity)
  exact actualOldNativeRatioHalfArbitraryReserve432 M0 ρ γ B K S τ hMp hρ hγ hB hK hS hτ
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioHalfCanonicalArbitraryRadius432
