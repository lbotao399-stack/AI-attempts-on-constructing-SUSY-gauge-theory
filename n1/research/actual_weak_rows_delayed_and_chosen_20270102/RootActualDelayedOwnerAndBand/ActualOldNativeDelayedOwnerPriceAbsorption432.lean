import ActualOldNativeDelayedWeakScale432
/-! Exact original delayed per-inner-seed cost. The count (256*(1+
(2*r+2))^4) is paid with the same physical t,tc, carry and weak E/B.
The three limits are the original stage scales, no split owner budget. -/
namespace Step17Source.Occupied.Marked
open Filter Topology Asymptotics
noncomputable section
set_option maxHeartbeats 1000000

theorem actualOldNativeDelayedTScale432(t:ℝ→ℝ)(Ct:ℝ)(hCt:0≤Ct)
    (ht:∀ᶠ v in atTop,0≤t v∧t v≤Ct*Real.exp (-v/2)*Real.exp ((Real.log v)^2)):
    Tendsto (fun v:ℝ=>v^8*(t v)^2) atTop (𝓝 0):=by
  have h:=isLittleO_log_rpow_rpow_atTop (s:=1) (2:ℝ) (by norm_num)
  have hl:=h.bound (c:=(1:ℝ)/4) (by norm_num)
  have hu:Tendsto (fun v:ℝ=>Ct^2*(v^8*Real.exp (-v/2))) atTop (𝓝 0):=by
    have he:∀v:ℝ,-(1/2:ℝ)*v=-v/2:=by intro v;ring
    simpa only [he,mul_zero] using
      (actualOldNativePolyExpLimit432 8 (1/2) (by norm_num)).const_mul (Ct^2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with v hv
    positivity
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
    have hs: (t v)^2≤Ct^2*Real.exp (-v/2):=by
      have hh:=pow_le_pow_left₀ htv.1 htu 2
      rw [mul_pow,←Real.exp_nat_mul] at hh
      have he:((2:ℕ):ℝ)*(-v/4)=-v/2:=by push_cast;ring
      rw [he] at hh
      exact hh
    convert mul_le_mul_of_nonneg_left hs (show 0≤v^8 by positivity) using 1 <;> ring

theorem actualOldNativeDelayedOwnerPriceAbsorption432
    (r t tc E B:ℝ→ℝ)(Cr cdc Ccarry c:ℝ)
    (hCr:0≤Cr)(hcd:0≤cdc)(hC:0≤Ccarry)(hc:0<c)
    (hr:∀ᶠ v in atTop,0≤r v∧r v≤Cr*v^2)
    (ht:∀ᶠ v in atTop,0<t v)
    (htc:∀ᶠ v in atTop,0≤tc v∧tc v≤2*t v)
    (hE:∀ᶠ v in atTop,0≤E v)(hB:∀ᶠ v in atTop,0≤B v)
    (hT:Tendsto (fun v:ℝ=>v^8*(t v)^2) atTop (𝓝 0))
    (hElim:Tendsto (fun v:ℝ=>v^8*(E v/t v)) atTop (𝓝 0))
    (hBlim:Tendsto (fun v:ℝ=>v^8*B v) atTop (𝓝 0)):
    ∀ᶠ v in atTop,
      (cdc*(tc v)^4/8+6*(Ccarry*tc v)*E v+3*(Ccarry*tc v)^2*B v)*
        (256*(1+(2*r v+2))^4)≤c/4*(t v)^2:=by
  let P:=256*(2*Cr+3)^4
  have hPl:0≤P:=by dsimp [P];positivity
  have hlim:Tendsto (fun v:ℝ=>P*(2*cdc*(v^8*(t v)^2)+
      12*Ccarry*(v^8*(E v/t v))+12*Ccarry^2*(v^8*B v))) atTop (𝓝 0):=by
    have h1:=hT.const_mul (2*cdc)
    have h2:=hElim.const_mul (12*Ccarry)
    have h3:=hBlim.const_mul (12*Ccarry^2)
    simpa using ((h1.add h2).add h3).const_mul P
  have hev:∀ᶠ v in atTop,P*(2*cdc*(v^8*(t v)^2)+
      12*Ccarry*(v^8*(E v/t v))+12*Ccarry^2*(v^8*B v))<c/4:=
    hlim.eventually (gt_mem_nhds (by linarith : (0:ℝ)<c/4))
  filter_upwards [hev,hr,ht,htc,hE,hB,eventually_ge_atTop (1:ℝ)] with v hv hr' ht' htc' hE' hB' hv1
  have hv0:0≤v:=by linarith
  have hv2:1≤v^2:=by nlinarith
  have hcount:256*(1+(2*r v+2))^4≤P*v^8:=by
    have hh:1+(2*r v+2)≤(2*Cr+3)*v^2:=by nlinarith [hr'.2]
    have hp:=pow_le_pow_left₀ (show 0≤1+(2*r v+2) by linarith [hr'.1]) hh 4
    calc
      _≤256*((2*Cr+3)*v^2)^4:=mul_le_mul_of_nonneg_left hp (by norm_num)
      _=_:=by dsimp [P];ring
  have htc2:(tc v)^2≤(2*t v)^2:=pow_le_pow_left₀ htc'.1 htc'.2 2
  have htc4:(tc v)^4≤(2*t v)^4:=pow_le_pow_left₀ htc'.1 htc'.2 4
  have hprice:cdc*(tc v)^4/8+6*(Ccarry*tc v)*E v+3*(Ccarry*tc v)^2*B v≤
      (2*cdc*(t v)^2+12*Ccarry*(E v/t v)+12*Ccarry^2*B v)*(t v)^2:=by
    have h1:=mul_le_mul_of_nonneg_left htc4 (show 0≤cdc/8 by positivity)
    have h2:=mul_le_mul_of_nonneg_left htc'.2 (show 0≤6*Ccarry*E v by positivity)
    have h3:=mul_le_mul_of_nonneg_left htc2 (show 0≤3*Ccarry^2*B v by positivity)
    field_simp [ht'.ne']
    nlinarith only [h1,h2,h3,mul_nonneg (show 0≤t v by positivity) (sub_nonneg.mpr h1),
      mul_nonneg (show 0≤t v by positivity) (sub_nonneg.mpr h2),
      mul_nonneg (show 0≤t v by positivity) (sub_nonneg.mpr h3)]
  calc
    _≤((2*cdc*(t v)^2+12*Ccarry*(E v/t v)+12*Ccarry^2*B v)*(t v)^2)*(P*v^8):=
      mul_le_mul hprice hcount (by positivity) (by positivity)
    _=(P*(2*cdc*(v^8*(t v)^2)+12*Ccarry*(v^8*(E v/t v))+12*Ccarry^2*(v^8*B v)))*(t v)^2:=by ring
    _≤_:=mul_le_mul_of_nonneg_right hv.le (sq_nonneg _)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDelayedTScale432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDelayedOwnerPriceAbsorption432
