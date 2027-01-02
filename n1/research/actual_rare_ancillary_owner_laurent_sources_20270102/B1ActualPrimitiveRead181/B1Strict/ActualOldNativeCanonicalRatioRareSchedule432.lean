import ActualOldNativeRatioPhysicalRareSiteCoverReserve432
import ActualOldNativeSelectedLinearRareRate432
import ActualOldNativeRatioHalfCanonicalRadius432
import ActualOldNativeCanonicalCovarianceLargeWindow432
/-! Fixed before period scalar source for ORIGINAL actual canonical
ratio read cover. Both actual linear source cap J=Cj*t and exact
own-window residual half cap δ retain their rare log-square radius.
No independent hLin/τ or actual physical covariance fit. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualResolventExponential851 XuGap.ActualNativeInverseShell851 Filter Topology
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000
theorem actualOldNativeCanonicalRatioRareSchedule432(L:ℕ)(m ρ B Cj Cβ Cb α c q Cy:ℝ)
    (hm:0<m)(hm1:m≤1)(hρ:0<ρ)(hB:0≤B)(hJ:0≤Cj)(hC:0≤Cβ)(hb:0≤Cb)(hα:0≤α)
    (hc:0<c)(hq:0≤q)(hCy:0≤Cy)(r y t:ℝ→ℝ)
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
      δ v*Real.exp α≤1/4∧ℓ v≤Real.exp (-σ*r v/100)∧∀b:ℕ,(b:ℝ)≤Cb*(1+r v)→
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
  let C:=Cβ*B^2*K^2*Cj
  have hC0:0≤C:=by unfold C;positivity
  have hℓ:=actualOldNativeSelectedLinearRareRate432 r y t σ c q Cy C hσ hc hq hCy hC0 hr hy ht
  obtain ⟨R,hR,hRS⟩:=actualOldNativeRatioPhysicalRareSiteCoverReserve432 L B K S a Cβ σ α Cb hB hK hS ha hC hσ hα hb
  let RH:=Classical.choose (actualOldNativeRatioHalfCanonicalRadius432 L m ρ B hm hm1 hρ hB)
  let RC:=Classical.choose (actualOldNativeCanonicalCovarianceLargeWindowRadius432 L m ρ B hm hm1 hρ hB)
  let Q:=max R (max RH RC)
  have hev:∀ᶠ v:ℝ in atTop,Q≤r v:=by
    filter_upwards [hr,eventually_ge_atTop (max 1 (Q/c))] with v hv hu
    have hv1:1≤v:=(le_max_left _ _).trans hu
    have hvq:Q≤c*v:=by have hh:Q≤v*c:=(div_le_iff₀ hc).mp ((le_max_right _ _).trans hu);simpa [mul_comm] using hh
    have hvv:v≤v^2:=by nlinarith [mul_nonneg (show 0≤v by linarith) (show 0≤v-1 by linarith)]
    exact (hvq.trans (mul_le_mul_of_nonneg_left hvv hc.le)).trans hv
  filter_upwards [hev,hℓ] with v hv hl
  have hℓb:ℓ v≤Real.exp (-σ*r v/100):=by
    have he:ℓ v=Real.sqrt (Real.sqrt (y v)*C*t v*Real.exp (-σ*(r v/25))):=by
      unfold ℓ ε C
      congr 1
      ring
    rw [he,show -σ*r v/100= -σ*(r v/100) by ring]
    exact hl
  have hr':R≤r v:=(le_max_left _ _).trans hv
  have hrpos:0≤r v:=by linarith [hR.trans hr']
  have hB0:((0:ℕ):ℝ)≤Cb*(1+r v):=by
    norm_num only [Nat.cast_zero]
    exact mul_nonneg hb (by linarith)
  have h0:=hRS (r v) hr' 0 hB0 (ℓ v) (Real.sqrt_nonneg _) hℓb
  have hδ:δ v*Real.exp α≤1/4:=h0.1
  have hRH:RH≤r v:=(le_max_left _ _).trans ((le_max_right _ _).trans hv)
  have hRC:RC≤r v:=(le_max_right _ _).trans ((le_max_right _ _).trans hv)
  refine ⟨hR.trans hr',hRH,hRC,hδ,hℓb,?_⟩
  intro b hb'
  exact (hRS (r v) hr' b hb' (ℓ v) (Real.sqrt_nonneg _) hℓb).2
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRatioRareSchedule432
