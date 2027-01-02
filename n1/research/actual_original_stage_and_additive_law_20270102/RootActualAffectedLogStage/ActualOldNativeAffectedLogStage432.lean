import ActualOldNativeAffectedOriginalThreshold432
namespace Step17Source.Occupied.Marked
open Filter Topology
noncomputable section
set_option maxHeartbeats 1100000
/-- The exact original p38 upper t band and affected radius are written
in v=log(gbar^-2), the same variable as the weak delayed reserve. -/
theorem actualOldNativeAffectedLogStage432
    (r t ρ:ℝ→ℝ)(Cr Ct C W bf κ Lfr δc:ℝ)
    (hCr:0≤Cr)(hCt:0≤Ct)(hC:0≤C)(hW:0≤W)(hbf:0<bf)(hκ:0<κ)(hLfr:0≤Lfr)(hδc:0<δc)
    (hr:∀ᶠ v in atTop,r v≤Cr*v^2)
    (ht:∀ᶠ v in atTop,0≤t v∧t v≤Ct*Real.exp (-v/2)*Real.exp ((Real.log v)^2))
    (hρ:∀ᶠ v in atTop,0≤ρ v∧ρ v≤r v):
    ∀ᶠ v in atTop,
      let T:=Real.exp (-(49:ℝ)/100*v)
      let Ca:=C*(256*(1+(ρ v+4))^4)
      0<T ∧ t v≤T ∧ 2*W*t v≤T ∧ Ca*t v≤(bf/16)*T ∧
      Ca*(t v)^2≤(κ/16)*T^2 ∧ T*(Lfr+4)≤δc:=by
  let T:ℝ→ℝ:=fun v=>Real.exp (-(49:ℝ)/100*v)
  let P:=256*(Cr+5)^4
  let Ca:ℝ→ℝ:=fun v=>C*(256*(1+(ρ v+4))^4)
  have hP:0≤P:=by dsimp [P];positivity
  have hcount:∀ᶠ v in atTop,0≤Ca v∧Ca v≤C*(P*v^8):=by
    filter_upwards [hr,hρ,eventually_ge_atTop (1:ℝ)] with v hv hrv hv1
    have hv2:1≤v^2:=by nlinarith
    have hl:1+(ρ v+4)≤(Cr+5)*v^2:=by nlinarith only [hv,hrv.2,hv2]
    have hh:=pow_le_pow_left₀ (show 0≤1+(ρ v+4) by linarith [hrv.1]) hl 4
    refine ⟨by dsimp [Ca];positivity,?_⟩
    calc
      _≤C*(256*((Cr+5)*v^2)^4):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by norm_num)) hC
      _=_:=by dsimp [P];ring
  have hratioBound:∀ᶠ v in atTop,0≤t v/T v∧t v/T v≤Ct*Real.exp ((Real.log v)^2-v/100):=by
    filter_upwards [ht] with v hv
    have hTp:0<T v:=Real.exp_pos _
    refine ⟨div_nonneg hv.1 hTp.le,(div_le_iff₀ hTp).2 ?_⟩
    calc
      _≤Ct*Real.exp (-v/2)*Real.exp ((Real.log v)^2):=hv.2
      _=Ct*Real.exp ((Real.log v)^2-v/100)*T v:=by
        dsimp [T]
        rw [mul_assoc,←Real.exp_add,mul_assoc,←Real.exp_add]
        congr 2 <;> ring
  have hlimit:Tendsto (fun v:ℝ=>v^8*Real.exp ((Real.log v)^2-v/100)) atTop (𝓝 0):=
    actualOldNativeLogSquareExpAbsorption432
  have hratio:Tendsto (fun v=>t v/T v) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hlimit.const_mul Ct)
    · exact hratioBound.mono fun _ hv=>hv.1
    · filter_upwards [hratioBound,eventually_ge_atTop (1:ℝ)] with v hv hv1
      have hv8:1≤v^8:=by simpa using pow_le_pow_left₀ (by norm_num :0≤(1:ℝ)) hv1 8
      exact hv.2.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hv8) (mul_nonneg hCt (Real.exp_nonneg ((Real.log v)^2-v/100)))])
  have hCab:Tendsto (fun v=>Ca v*(t v/T v)) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun v:ℝ=>(C*P*Ct)*(v^8*Real.exp ((Real.log v)^2-v/100))) atTop (𝓝 0) by simpa using hlimit.const_mul (C*P*Ct))
    · filter_upwards [hcount,hratioBound] with v hv ht';exact mul_nonneg hv.1 ht'.1
    · filter_upwards [hcount,hratioBound] with v hv ht'
      calc
        _≤(C*(P*v^8))*(Ct*Real.exp ((Real.log v)^2-v/100)):=mul_le_mul hv.2 ht'.2 ht'.1 (by positivity)
        _=_:=by ring
  have hT:Tendsto T atTop (𝓝 0):=Real.tendsto_exp_atBot.comp
    ((tendsto_const_mul_atBot_of_neg (by norm_num :-(49:ℝ)/100<0)).2 tendsto_id)
  have hTL:Tendsto (fun v=>T v*(Lfr+4)) atTop (𝓝 0):=by simpa using hT.mul_const (Lfr+4)
  have hPos:0<min (bf/16) (κ/16):=lt_min (by positivity) (by positivity)
  have hRp:0<1/(2*W+1):=by positivity
  filter_upwards [hcount,hratioBound,hCab.eventually (gt_mem_nhds hPos),
    hratio.eventually (gt_mem_nhds hRp),hTL.eventually (gt_mem_nhds hδc)] with v hcv hrv hca hR hsm
  dsimp only
  have hTp:0<T v:=Real.exp_pos _
  have hden:0<2*W+1:=by positivity
  have hR0: (t v/T v)*(2*W+1)≤1:=(le_div_iff₀ hden).1 hR.le
  have hR1:t v/T v≤1:=by nlinarith only [hR0,mul_nonneg hrv.1 hW]
  have hR2:2*W*(t v/T v)≤1:=by nlinarith only [hR0,hrv.1]
  have hF:Ca v*(t v/T v)≤bf/16:=hca.le.trans (min_le_left _ _)
  have hN:Ca v*(t v/T v)≤κ/16:=hca.le.trans (min_le_right _ _)
  have hN2:Ca v*(t v/T v)^2≤κ/16:=by
    have hh:=mul_le_mul_of_nonneg_left hR1 (mul_nonneg hcv.1 hrv.1)
    nlinarith only [hN,hh]
  refine ⟨hTp,by simpa only [one_mul] using (div_le_iff₀ hTp).1 hR1,?_,?_,?_,hsm.le⟩
  · have he:2*W*(t v/T v)=(2*W*t v)/T v:=by ring
    rw [he] at hR2
    simpa using (div_le_iff₀ hTp).1 hR2
  · have he:Ca v*(t v/T v)=Ca v*t v/T v:=by ring
    rw [he] at hF
    exact (div_le_iff₀ hTp).1 hF
  · have he:Ca v*(t v/T v)^2=Ca v*(t v)^2/(T v)^2:=by ring
    rw [he] at hN2
    exact (div_le_iff₀ (sq_pos_of_pos hTp)).1 hN2
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffectedLogStage432
