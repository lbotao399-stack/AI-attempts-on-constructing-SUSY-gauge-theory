import ActualOldNativeLiteralT0FineStageAdmissions432
import ActualOldNativeLiteralT0StageSupportBudget432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Filter Topology
noncomputable section
set_option maxHeartbeats 2000000
set_option quotPrecheck false

/-- A single fixed physical stage chooses the same exact T0 DQ constants,
common support threshold and both Taylor margins before selecting a period
or a field. The historical cutoff remains the actual cutoff; no fitted
independent B, radius or DQ price is required. -/
theorem actualOldNativeLiteralT0JointStageAdmission432
    (step:ActualOrdinaryHistoryStep)(t tc:ℝ→ℝ)(Ct δF δQ δ Wth cchart cfrozen dchart:ℝ)
    (hCt:0≤Ct)(hF:0<δF)(hQ:0<δQ)(hd:0<dchart)
    (ht:∀ᶠ s in atTop,0≤t s∧t s≤Ct*Real.exp (-s/2)*Real.exp ((Real.log s)^2))
    (htc:∀ᶠ s in atTop,0≤tc s∧tc s≤2*t s):
    let P:=actualOldNativeT0Radius432 step.L step.J
    let p:=2*P+1
    let Kroute:=step.L+8*P
    let Dn:=2*(Kroute/step.L)+4
    let W0:=2*cchart+cfrozen
    ∃R0 R Cd:ℝ,0≤R0∧0<R∧0≤Cd∧
      (∀k:Fin 3,actualOldNativeAnnularSameBorelDQPricePredicate432 (step:=step)
        (actualOldNativeT0Root432 step.L step.J) (actualOldNativeT0Member432 step.L step.J)
        Kroute k R Cd) ∧
      (∀(r:ℝ)(cut:ℕ),R0≤r→(cut:ℝ)/(step.L:ℝ)≤r→
        ∃B:ℝ,0≤B∧actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P≤B∧
          (((cut+5)/step.L+1:ℕ):ℝ)≤B∧(Dn:ℝ)≤B∧
          B+(((2*step.L+2*Kroute+2+2)/step.L+1:ℕ):ℝ)≤2*r∧
          ((Dn+2:ℕ):ℝ)≤2*r∧(cut:ℝ)/(step.L:ℝ)+1≤2*r) ∧
      ∀ᶠ s in atTop,
        0≤tc s ∧ tc s≤2*t s ∧ tc s≤1 ∧
        96*(p:ℝ)^10*(2*(δ*t s))<δF ∧
        3*(Kroute:ℝ)*(6*t s*(2*((2*step.L+2*Kroute+2:ℕ):ℝ)+2))<1 ∧
        3*(Kroute:ℝ)*(6*t s*(2*((2*step.L+2*Kroute+2:ℕ):ℝ)+2))<δF ∧
        actualOldNativeRelativeCopyConstant432 step.L Kroute (2*Wth)*t s<dchart ∧
        6*tc s*(2*(Dn:ℝ)+2)≤R ∧
        25*(Kroute:ℝ)*(6*tc s*(2*(Dn:ℝ)+2)+4*W0*t s)<1 ∧
        3*(Kroute:ℝ)*(6*tc s*(2*(Dn:ℝ)+2)+4*W0*t s)<δF ∧
        (25*(Kroute:ℝ)*(6*tc s*(2*(Dn:ℝ)+2)+4*W0*t s))^2/2<δQ ∧
        6*W0*t s≤1 :=by
  intro P p Kroute Dn W0
  obtain ⟨R0,hR0,hB⟩:=actualOldNativeLiteralT0StageSupportBudget432 step
  obtain ⟨R,Cd,hR,hCd,hPrice,hn⟩:=
    actualOldNativeLiteralT0NoiseStageAdmissions432 step t tc Ct δF δQ cchart cfrozen hCt hF hQ ht htc
  have hf:=actualOldNativeLiteralT0FineStageAdmissions432 step t Ct δF Wth dchart hCt hF hd ht
  refine ⟨R0,R,Cd,hR0,hR,hCd,hPrice,hB,?_⟩
  have ht8:=actualOldNativeAnnularTLimit432 t Ct hCt ht
  have ht0:Tendsto t atTop (𝓝 0):=by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht8 ?_ ?_
    · filter_upwards [ht] with s hs; exact hs.1
    · filter_upwards [ht,eventually_ge_atTop (1:ℝ)] with s hs h1
      have hp:(1:ℝ)≤s^8:=by simpa using pow_le_pow_left₀ (by norm_num : 0≤(1:ℝ)) h1 8
      simpa using mul_le_mul_of_nonneg_right hp hs.1
  have htc0:Tendsto tc atTop (𝓝 0):=by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun s=>2*t s) atTop (𝓝 0) by simpa using ht0.const_mul 2) ?_ ?_
    · filter_upwards [htc] with s hs; exact hs.1
    · filter_upwards [htc] with s hs; exact hs.2
  have hSmall:Tendsto (fun s=>96*(p:ℝ)^10*(2*(δ*t s))) atTop (𝓝 0):=by
    simpa using ((ht0.const_mul δ).const_mul 2).const_mul (96*(p:ℝ)^10)
  filter_upwards [htc,htc0.eventually (gt_mem_nhds (by norm_num:0<(1:ℝ))),
    hSmall.eventually (gt_mem_nhds hF),hf,hn] with s hs h1 h2 h3 h4
  exact ⟨hs.1,hs.2,h1.le,h2,h3.1,h3.2.1,h3.2.2,h4.1,h4.2.1,h4.2.2.1,h4.2.2.2.1,h4.2.2.2.2⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0JointStageAdmission432
