import ActualOldNativeLiteralT0NoiseStageAdmissions432
import ActualOldNativeCanonicalHeldLocalRelativeCopy432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Filter Topology
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
/-- The same literal T0 stage also pays the fine actual local raw/held
comparison and original chart condition before choosing any period.
All quantities in the two raw path bounds are the fixed literal
rectangle length and read radius, not a fitted numerical supplier. -/
theorem actualOldNativeLiteralT0FineStageAdmissions432
    (step:ActualOrdinaryHistoryStep)(t:ℝ→ℝ)(Ct δF Wth dchart:ℝ)
    (hCt:0≤Ct)(hF:0<δF)(hd:0<dchart)
    (ht:∀ᶠ s in atTop,0≤t s∧t s≤Ct*Real.exp (-s/2)*Real.exp ((Real.log s)^2)):
    let Kroute:=step.L+8*actualOldNativeT0Radius432 step.L step.J
    ∀ᶠ s in atTop,
      3*(Kroute:ℝ)*(6*t s*(2*((2*step.L+2*Kroute+2:ℕ):ℝ)+2))<1 ∧
      3*(Kroute:ℝ)*(6*t s*(2*((2*step.L+2*Kroute+2:ℕ):ℝ)+2))<δF ∧
      actualOldNativeRelativeCopyConstant432 step.L Kroute (2*Wth)*t s<dchart :=by
  intro Kroute
  have ht8:=actualOldNativeAnnularTLimit432 t Ct hCt ht
  have ht0:Tendsto t atTop (𝓝 0):=by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht8 ?_ ?_
    · filter_upwards [ht] with s hs
      exact hs.1
    · filter_upwards [ht,eventually_ge_atTop (1:ℝ)] with s hs h1
      have hp:(1:ℝ)≤s^8:=by simpa using pow_le_pow_left₀ (by norm_num : 0≤(1:ℝ)) h1 8
      simpa using mul_le_mul_of_nonneg_right hp hs.1
  have hA:Tendsto (fun s=>3*(Kroute:ℝ)*(6*t s*(2*((2*step.L+2*Kroute+2:ℕ):ℝ)+2))) atTop (𝓝 0):=by
    simpa using ((ht0.const_mul 6).mul_const (2*((2*step.L+2*Kroute+2:ℕ):ℝ)+2)).const_mul (3*(Kroute:ℝ))
  have hC:Tendsto (fun s=>actualOldNativeRelativeCopyConstant432 step.L Kroute (2*Wth)*t s) atTop (𝓝 0):=by
    simpa using ht0.const_mul (actualOldNativeRelativeCopyConstant432 step.L Kroute (2*Wth))
  filter_upwards [hA.eventually (gt_mem_nhds (by norm_num:0<(1:ℝ))),
    hA.eventually (gt_mem_nhds hF),hC.eventually (gt_mem_nhds hd)] with s h1 h2 h3
  exact ⟨h1,h2,h3⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0FineStageAdmissions432
