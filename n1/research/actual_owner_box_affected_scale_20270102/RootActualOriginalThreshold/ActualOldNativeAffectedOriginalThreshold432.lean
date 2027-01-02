import ActualOldNativeAffectedScaleAbsorption432

/-! Literal original threshold T=gbar^(49/50), true affected count
256*(ρ+5)^4 from the signed owner anchor cover. Retain original t upper
comparison and r=O(log(gbar^-2)^2); hence the actual affected large
linear/noise budget and actual Box smallness are paid eventually for
fixed stage numerical constants. -/
namespace Step17Source.Occupied.Marked
open Filter Topology
noncomputable section

theorem actualOldNativeAffectedCountFloor432(ρ:ℝ)(hρ:0≤ρ):
    256*(1+(ρ+4))^4≤(256*6^4:ℝ)*((2*⌊ρ⌋₊+1:ℕ):ℝ)^4:=by
  have hfloor:ρ<((⌊ρ⌋₊:ℕ):ℝ)+1:=Nat.lt_floor_add_one ρ
  have h0:0≤((⌊ρ⌋₊:ℕ):ℝ):=by positivity
  have h:1+(ρ+4)≤6*((2*⌊ρ⌋₊+1:ℕ):ℝ):=by
    push_cast
    linarith
  have hp:=pow_le_pow_left₀ (by linarith :0≤1+(ρ+4)) h 4
  nlinarith only [hp]

theorem actualOldNativeAffectedOriginalThreshold432(r t ρ:ℝ→ℝ)(Cr Ct C W bf κ Lfr δc:ℝ)
    (hCr:0≤Cr)(hCt:0≤Ct)(hC:0≤C)(hW:0≤W)(hbf:0<bf)(hκ:0<κ)(hLfr:0≤Lfr)(hδc:0<δc)
    (hr:∀ᶠ x in 𝓝[>] (0:ℝ),r x≤Cr*(Real.log (x^(-2:ℝ)))^2)
    (ht:∀ᶠ x in 𝓝[>] (0:ℝ),0≤t x∧t x≤Ct*x*Real.exp ((Real.log (Real.log (x^(-2:ℝ))))^2))
    (hρ:∀ᶠ x in 𝓝[>] (0:ℝ),0≤ρ x∧ρ x≤r x):
    ∀ᶠ x in 𝓝[>] (0:ℝ),
      let T:=x^((49:ℝ)/50)
      let Ca:=C*(256*(1+(ρ x+4))^4)
      0<T ∧ t x≤T ∧ 2*W*t x≤T ∧ Ca*t x≤(bf/16)*T ∧
      Ca*(t x)^2≤(κ/16)*T^2 ∧ T*(Lfr+4)≤δc:=by
  let T:=fun x:ℝ=>x^((49:ℝ)/50)
  let D:=C*(256*6^4:ℝ)/24
  have hD:0≤D:=by dsimp [D];positivity
  have hscale:=actualOldNativeAffectedScaleAbsorption432 r t ρ Cr Ct D hCr hCt hD hr ht hρ
  have ha0:∀ᶠ x in 𝓝[>] (0:ℝ),0≤(0:ℝ)∧0≤r x:=hρ.mono fun x hx=>⟨le_rfl,hx.1.trans hx.2⟩
  have hratio:=actualOldNativeAffectedScaleAbsorption432 r t (fun _=>0) Cr Ct (1/24)
    hCr hCt (by norm_num) hr ht ha0
  have hratio':Tendsto (fun x:ℝ=>t x/T x) (𝓝[>] 0) (𝓝 0):=by
    norm_num [T] at hratio
    exact hratio
  have hT:Tendsto T (𝓝[>] 0) (𝓝 0):=by
    have hc:=Real.continuousAt_rpow_const (0:ℝ) ((49:ℝ)/50) (Or.inr (by norm_num))
    have he:((0:ℝ)^((49:ℝ)/50))=0:=Real.zero_rpow (by norm_num)
    have hc':=hc.tendsto
    rw [he] at hc'
    exact hc'.mono_left nhdsWithin_le_nhds
  have hTL:Tendsto (fun x=>T x*(Lfr+4)) (𝓝[>] 0) (𝓝 0):=by simpa using hT.mul_const (Lfr+4)
  have hPos:0<(min (bf/16) (κ/16)):=lt_min (by positivity) (by positivity)
  have hRatioPos:0<(1/(2*W+1)):=by positivity
  filter_upwards [self_mem_nhdsWithin,ht,hρ,
    (hscale.eventually (gt_mem_nhds hPos)),(hratio'.eventually (gt_mem_nhds hRatioPos)),
    (hTL.eventually (gt_mem_nhds hδc))] with x hx htx hrx hAbs hRatio hSmall
  dsimp only
  have hx0:0<x:=hx
  have hTp:0<T x:=Real.rpow_pos_of_pos hx0 _
  have hd:0≤t x/T x:=div_nonneg htx.1 hTp.le
  have hden:0<2*W+1:=by positivity
  have hh: t x/T x*(2*W+1)≤1:=(le_div_iff₀ hden).mp hRatio.le
  have hR:t x/T x≤1:=by nlinarith only [hh,mul_nonneg hd hW]
  have hRW:2*W*(t x/T x)≤1:=by nlinarith only [hh,hd]
  have hCa:0≤C*(256*(1+(ρ x+4))^4):=by positivity
  have hCmp: C*(256*(1+(ρ x+4))^4)*(t x/T x)≤
      24*D*((2*⌊ρ x⌋₊+1:ℕ):ℝ)^4*(t x/T x):=by
    have h0:=actualOldNativeAffectedCountFloor432 (ρ x) hrx.1
    have h1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h0 hC) hd
    dsimp [D] at *
    nlinarith only [h1]
  have hF:C*(256*(1+(ρ x+4))^4)*(t x/T x)≤bf/16:=hCmp.trans (hAbs.le.trans (min_le_left _ _))
  have hN:C*(256*(1+(ρ x+4))^4)*(t x/T x)≤κ/16:=hCmp.trans (hAbs.le.trans (min_le_right _ _))
  have hNs:C*(256*(1+(ρ x+4))^4)*(t x/T x)^2≤κ/16:=by
    have hn:=mul_le_mul_of_nonneg_left hR (mul_nonneg hCa hd)
    nlinarith only [hN,hn]
  refine ⟨hTp,?_,?_,?_,?_,hSmall.le⟩
  · simpa [T] using (div_le_iff₀ hTp).mp hR
  · have he:2*W*(t x/T x)=(2*W*t x)/T x:=by ring
    rw [he] at hRW
    simpa [T] using (div_le_iff₀ hTp).mp hRW
  · have he:C*(256*(1+(ρ x+4))^4)*(t x/T x)=
        (C*(256*(1+(ρ x+4))^4)*t x)/T x:=by ring
    rw [he] at hF
    exact (div_le_iff₀ hTp).mp hF
  · have he:C*(256*(1+(ρ x+4))^4)*(t x/T x)^2=
        (C*(256*(1+(ρ x+4))^4)*(t x)^2)/(T x)^2:=by ring
    rw [he] at hNs
    exact (div_le_iff₀ (sq_pos_of_pos hTp)).mp hNs
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffectedOriginalThreshold432
