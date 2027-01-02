import ActualOldNativeCanonicalRatioRareSchedule432
import ActualOldNativeRatioGaussianHitRareReserve432
/-! Fixed before period scalar source for ORIGINAL actual canonical
ratio read cover. Both actual linear source cap J=Cj*t and exact
own-window residual half cap δ retain their rare log-square radius.
No independent hLin/τ or actual physical covariance fit. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualResolventExponential851 XuGap.ActualNativeInverseShell851 Filter Topology
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000
theorem actualOldNativeCanonicalRatioRareGaussianSchedule432(L p:ℕ)(m ρ B Cj Cβ Cb α c q Cy Cs:ℝ)
    (hm:0<m)(hm1:m≤1)(hρ:0<ρ)(hB:0≤B)(hJ:0≤Cj)(hC:0≤Cβ)(hb:0≤Cb)(hα:0≤α)
    (hc:0<c)(hq:0≤q)(hCy:0≤Cy)(hCs:0≤Cs)(r y t:ℝ→ℝ)
    (hr:∀ᶠ v:ℝ in atTop,c*v^2≤r v)(hy:∀ᶠ v:ℝ in atTop,0≤y v∧y v≤Cy*Real.exp (q*v))
    (ht:∀ᶠ v:ℝ in atTop,0≤t v∧t v≤1):
    let M0:=B+2
    let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
    let σ:=min (ρ/2) (γ/4)
    let η:=σ/4
    let K:=M0⁻¹*splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
    let S:=actualOldNativeRatioHalfShell432 L η
    let a:=Real.sqrt B*S
    let ε:=fun v=>Real.exp (-σ*(r v/25))*(B*K)
    let δ:=fun v=>Real.sqrt (B*(K*ε v))*S
    let ℓ:=fun v=>Real.sqrt (Cβ*Real.sqrt (y v)*(B*(ε v*K)*(Cj*t v)))
    ∀ᶠ v:ℝ in atTop,200≤r v∧Classical.choose (actualOldNativeRatioHalfCanonicalRadius432 L m ρ B hm hm1 hρ hB)≤r v∧
      Classical.choose (actualOldNativeCanonicalCovarianceLargeWindowRadius432 L m ρ B hm hm1 hρ hB)≤r v∧
      δ v*Real.exp α≤1/4∧ℓ v≤Real.exp (-σ*r v/100)∧
      δ v≤1/4∧ℓ v+6*δ v*Real.sqrt (Cβ/2)*a≤1∧
      (∀s:ℝ,0≤s→s≤Cs→4*(p:ℝ)*(ℓ v+6*δ v*Real.sqrt (Cβ/2)*a)*(s*(K+1))≤1)∧∀b:ℕ,(b:ℝ)≤Cb*(1+r v)→
      (((2*b+1)^4*(12*L^4):ℕ):ℝ)*(ℓ v*Real.exp α+6*δ v*Real.sqrt (Cβ/2)*a*Real.exp (3*α))≤Real.exp (-σ*r v/200):=by
  intro M0 γ σ η K S a ε δ ℓ
  have hm0:m<M0:=by unfold M0;linarith
  have hMp:0<M0:=by unfold M0;linarith
  have hW:1≤1+B/M0:=by linarith [div_nonneg hB hMp.le]
  have hq0:0<(M0-m)/M0:=div_pos (by linarith) hMp
  have hql:(M0-m)/M0<1:=(div_lt_iff₀ hMp).mpr (by linarith)
  have hγ:0<γ:=actualSplitRatePositive _ _ _ hρ hW hq0 hql
  have hσ:0<σ:=lt_min (by positivity) (by positivity)
  have hη:0<η:=by unfold η;positivity
  have hK:0≤K:=by
    have hShell:0≤actualOldNativeInverseShellCap432 L γ:=by
      unfold actualOldNativeInverseShellCap432
      exact mul_nonneg (Real.exp_nonneg _) (tsum_nonneg (fun _=>by positivity))
    dsimp [K,splitConstant,splitAlpha]
    have hl:0≤Real.log (1+B/M0):=Real.log_nonneg hW
    positivity
  have hS:0≤S:=by
    unfold S actualOldNativeRatioHalfShell432
    exact mul_nonneg (Real.exp_nonneg _) (tsum_nonneg (fun _=>by positivity))
  have ha:0≤a:=by unfold a;positivity
  have hKc:0≤K+1:=by linarith
  obtain ⟨R,hR,hHit⟩:=actualOldNativeRatioGaussianHitRareReserve432 B K S a Cβ σ (K+1) Cs p hB hK hS ha hC hσ hKc hCs
  have hs:=actualOldNativeCanonicalRatioRareSchedule432 L m ρ B Cj Cβ Cb α c q Cy hm hm1 hρ hB hJ hC hb hα hc hq hCy r y t hr hy ht
  have hev:∀ᶠ v:ℝ in atTop,R≤r v:=by
    filter_upwards [hr,eventually_ge_atTop (max 1 (R/c))] with v hv hu
    have hv1:1≤v:=(le_max_left _ _).trans hu
    have hvq:R≤c*v:=by have hh:R≤v*c:=(div_le_iff₀ hc).mp ((le_max_right _ _).trans hu);simpa [mul_comm] using hh
    have hvv:v≤v^2:=by nlinarith [mul_nonneg (show 0≤v by linarith) (show 0≤v-1 by linarith)]
    exact (hvq.trans (mul_le_mul_of_nonneg_left hvv hc.le)).trans hv
  filter_upwards [hev,hs] with v hv hs
  obtain ⟨hr0,hRH,hRC,hδ,hℓ,hRoot⟩:=hs
  have h0:=hHit (r v) hv (ℓ v) 0 (Real.sqrt_nonneg _) hℓ (by norm_num) hCs
  refine ⟨hr0,hRH,hRC,hδ,hℓ,h0.1,h0.2.1,?_,hRoot⟩
  intro s hs0 hsc
  exact (hHit (r v) hv (ℓ v) s (Real.sqrt_nonneg _) hℓ hs0 hsc).2.2
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRatioRareGaussianSchedule432
