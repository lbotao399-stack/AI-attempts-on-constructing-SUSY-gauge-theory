import ActualOldNativeDelayedActualStage432
namespace Step17Source.Occupied.Marked
open Filter Topology Asymptotics
noncomputable section
set_option maxHeartbeats 1000000
/-- From the original comparable band, the eighth power of the
log-scale can pay one actual t. This is the annular Taylor order
required after dividing the actual square price by t². -/
theorem actualOldNativeAnnularTLimit432(t:ℝ→ℝ)(Ct:ℝ)(hCt:0≤Ct)
    (ht:∀ᶠ v in atTop,0≤t v∧t v≤Ct*Real.exp (-v/2)*Real.exp ((Real.log v)^2)):
    Tendsto (fun v:ℝ=>v^8*t v) atTop (𝓝 0):=by
  have h:=isLittleO_log_rpow_rpow_atTop (s:=1) (2:ℝ) (by norm_num)
  have hl:=h.bound (c:=(1:ℝ)/4) (by norm_num)
  have hu:Tendsto (fun v:ℝ=>Ct*(v^8*Real.exp (-v/4))) atTop (𝓝 0):=by
    have he:∀v:ℝ,-(1/4:ℝ)*v=-v/4:=by intro v;ring
    simpa only [he,mul_zero] using
      (actualOldNativePolyExpLimit432 8 (1/4) (by norm_num)).const_mul Ct
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [ht] with v hv
    exact mul_nonneg (by positivity) hv.1
  · filter_upwards [ht,hl,eventually_ge_atTop (1:ℝ)] with v htv hv hv1
    have hv0:0≤v:=by linarith
    have hlog:(Real.log v)^2≤(1:ℝ)/4*v:=by
      simpa [Real.rpow_natCast,Real.rpow_one,abs_of_nonneg hv0,
        abs_of_nonneg (sq_nonneg (Real.log v))] using hv
    have htu:t v≤Ct*Real.exp (-v/4):=by
      calc
        _≤Ct*Real.exp (-v/2)*Real.exp ((Real.log v)^2):=htv.2
        _=Ct*Real.exp (-v/2+(Real.log v)^2):=by rw [mul_assoc,←Real.exp_add]
        _≤_:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hCt
    calc
      _≤v^8*(Ct*Real.exp (-v/4)):=mul_le_mul_of_nonneg_left htu (by positivity)
      _=_:=by ring

/-- Exact product price for actual true and filled residuals O(t),
with actual affine Taylor remainder O(t²). If the true bound is
C*t and the error E, use (C+CE)*t when t≤1, not a new affine row. -/
theorem actualOldNativeAnnularTaylorProductLimit432(t A E:ℝ→ℝ)(CA CE:ℝ)
    (hCA:0≤CA)(hCE:0≤CE)
    (ht:∀ᶠ v in atTop,0<t v∧t v≤1)
    (hA:∀ᶠ v in atTop,0≤A v∧A v≤CA*t v+E v)
    (hE:∀ᶠ v in atTop,0≤E v∧E v≤CE*(t v)^2)
    (hT:Tendsto (fun v:ℝ=>v^8*t v) atTop (𝓝 0)):
    Tendsto (fun v:ℝ=>v^8*(A v*E v/(t v)^2)) atTop (𝓝 0):=by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun v:ℝ=>((CA+CE)*CE)*(v^8*t v)) atTop (𝓝 0) by simpa using hT.const_mul ((CA+CE)*CE))
  · filter_upwards [hA,hE] with v hAv hEv
    exact mul_nonneg (by positivity) (div_nonneg (mul_nonneg hAv.1 hEv.1) (sq_nonneg _))
  · filter_upwards [ht,hA,hE] with v htv hAv hEv
    have hts:(t v)^2≤t v:=by nlinarith only [mul_nonneg htv.1.le (sub_nonneg.mpr htv.2)]
    have hAb:A v≤(CA+CE)*t v:=by nlinarith only [hAv.2,hEv.2,mul_le_mul_of_nonneg_left hts hCE]
    have hP:A v*E v≤((CA+CE)*t v)*(CE*(t v)^2):=mul_le_mul hAb hEv.2 hEv.1 (mul_nonneg (add_nonneg hCA hCE) htv.1.le)
    have hh:(A v*E v)/(t v)^2≤((CA+CE)*CE)*t v:=by
      apply (div_le_iff₀ (sq_pos_of_pos htv.1)).2
      calc
        _≤((CA+CE)*t v)*(CE*(t v)^2):=hP
        _=_:=by ring
    calc
      _≤v^8*(((CA+CE)*CE)*t v):=mul_le_mul_of_nonneg_left hh (by positivity)
      _=_:=by ring

/-- The true scheduled coarse annular loss uses the same weak raw
Dm,Dg rates and tc ≤ 2t, so its eighth-log normalized price tends to
zero under the exact earlier weak asymptotic certificates. -/
theorem actualOldNativeAnnularCoarsePriceLimit432
    (t tc V Dm Dg:ℝ→ℝ)(cdc Ccarry:ℝ)
    (hcd:0≤cdc)(hC:0≤Ccarry)
    (ht:∀ᶠ v in atTop,0<t v)(htc:∀ᶠ v in atTop,0≤tc v∧tc v≤2*t v)
    (hV:∀ᶠ v in atTop,0≤V v∧V v≤Ccarry*tc v)
    (hDm:∀ᶠ v in atTop,0≤Dm v)(hDg:∀ᶠ v in atTop,0≤Dg v)
    (hT:Tendsto (fun v=>v^8*(t v)^2) atTop (𝓝 0))
    (hM:Tendsto (fun v=>v^8*(Dm v/t v)) atTop (𝓝 0))
    (hG:Tendsto (fun v=>v^8*Dg v) atTop (𝓝 0)):
    Tendsto (fun v=>v^8*((cdc*(tc v)^4/8+6*V v*Dm v+3*(V v)^2*Dg v)/(t v)^2)) atTop (𝓝 0):=by
  have hu:Tendsto (fun v=>2*cdc*(v^8*(t v)^2)+12*Ccarry*(v^8*(Dm v/t v))+12*Ccarry^2*(v^8*Dg v)) atTop (𝓝 0):=by
    simpa using ((hT.const_mul (2*cdc)).add (hM.const_mul (12*Ccarry))).add (hG.const_mul (12*Ccarry^2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [ht,hV,hDm,hDg] with v htv hVv hMv hGv
    exact mul_nonneg (by positivity) (div_nonneg (add_nonneg (add_nonneg (div_nonneg (mul_nonneg hcd (by positivity :0≤(tc v)^4)) (by norm_num)) (mul_nonneg (mul_nonneg (by norm_num) hVv.1) hMv)) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hGv)) (sq_nonneg _))
  · filter_upwards [ht,htc,hV,hDm,hDg] with v htv htcv hVv hMv hGv
    have hVc:V v≤2*Ccarry*t v:=hVv.2.trans (by nlinarith only [mul_le_mul_of_nonneg_left htcv.2 hC])
    have hsV:=pow_le_pow_left₀ hVv.1 hVc 2
    have hsTc:=pow_le_pow_left₀ htcv.1 htcv.2 4
    have hP:cdc*(tc v)^4/8+6*V v*Dm v+3*(V v)^2*Dg v≤
      2*cdc*(t v)^4+12*Ccarry*t v*Dm v+12*Ccarry^2*(t v)^2*Dg v:=by
      have h1:=mul_le_mul_of_nonneg_left hsTc (show 0≤cdc/8 by positivity)
      have h2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVc (by norm_num:0≤(6:ℝ))) hMv
      have h3:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsV (by norm_num:0≤(3:ℝ))) hGv
      nlinarith only [h1,h2,h3]
    have hh:(cdc*(tc v)^4/8+6*V v*Dm v+3*(V v)^2*Dg v)/(t v)^2≤
      2*cdc*(t v)^2+12*Ccarry*(Dm v/t v)+12*Ccarry^2*Dg v:=by
      apply (div_le_iff₀ (sq_pos_of_pos htv)).2
      calc
        _≤2*cdc*(t v)^4+12*Ccarry*t v*Dm v+12*Ccarry^2*(t v)^2*Dg v:=hP
        _=_:=by field_simp [htv.ne'] <;> ring
    calc
      _≤v^8*(2*cdc*(t v)^2+12*Ccarry*(Dm v/t v)+12*Ccarry^2*Dg v):=mul_le_mul_of_nonneg_left hh (by positivity)
      _=_:=by ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularTLimit432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularTaylorProductLimit432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularCoarsePriceLimit432
