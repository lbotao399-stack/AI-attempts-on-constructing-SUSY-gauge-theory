import ActualOldNativeAffectedScaleAbsorption432
/-! At fixed actual stage constants, all original unaffected local
price contributions pay the delayed count factor. v=log(gbar^-2),
tlarge=exp(-49 v/100), and t≥exp(-v/2) retain the physical lower
coupling scale. No changed tlarge exponent. -/
namespace Step17Source.Occupied.Marked
open Filter Topology Asymptotics
noncomputable section
set_option maxHeartbeats 1000000

theorem actualOldNativePolyExpLimit432(k:ℕ)(a:ℝ)(ha:0<a):
    Tendsto (fun v:ℝ=>v^k*Real.exp (-a*v)) atTop (𝓝 0):=by
  simpa [Real.rpow_natCast] using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) a ha)

theorem actualOldNativeDelayedLogTail432(r:ℝ→ℝ)(c η:ℝ)(hc:0<c)(hη:0<η)
    (hr:∀ᶠ v in atTop,c*v^2≤r v):
    ∀ᶠ v in atTop,Real.exp (-(η/2)*r v)≤Real.exp (-v):=by
  filter_upwards [hr,eventually_ge_atTop (2/(η*c))] with v hv hlarge
  have hp:0<η*c:=mul_pos hη hc
  have hv1:0≤v:=(div_nonneg (by norm_num) hp.le).trans hlarge
  have hm:2≤η*c*v:=by simpa only [mul_comm v] using (div_le_iff₀ hp).mp hlarge
  apply Real.exp_le_exp.mpr
  nlinarith only [hm,hv1,mul_nonneg (sub_nonneg.mpr hm) hv1,
    mul_le_mul_of_nonneg_left hv (show 0≤η/2 by positivity)]

/-- Exact weak-field/tail prices after division by the original fine t;
up to polynomial logs every term is exponentially decaying in v. -/
theorem actualOldNativeDelayedWeakScaleBudgets432
    (r t δ E B:ℝ→ℝ)(c η Cδ CE CB:ℝ)
    (hc:0<c)(hη:0<η)(hCδ:0≤Cδ)(hCE:0≤CE)(hCB:0≤CB)
    (hr:∀ᶠ v in atTop,c*v^2≤r v)
    (ht:∀ᶠ v in atTop,Real.exp (-v/2)≤t v)
    (hδ:∀ᶠ v in atTop,0≤δ v∧δ v≤Cδ*(1+v^2)*Real.exp (-(49:ℝ)/100*v))
    (hE:∀ᶠ v in atTop,0≤E v∧E v≤CE*((δ v)^2+δ v*Real.exp (-(η/2)*r v)))
    (hB:∀ᶠ v in atTop,0≤B v∧B v≤CB*(δ v+Real.exp (-(η/2)*r v))):
    Tendsto (fun v:ℝ=>v^8*(E v/t v)) atTop (𝓝 0)∧
    Tendsto (fun v:ℝ=>v^8*B v) atTop (𝓝 0):=by
  have htTail:=actualOldNativeDelayedLogTail432 r c η hc hη hr
  have hbounds:∀ᶠ v in atTop,
      0≤E v/t v∧E v/t v≤CE*(4*Cδ^2+2*Cδ)*v^4*Real.exp (-v/4)∧
        0≤B v∧B v≤CB*(2*Cδ+1)*v^2*Real.exp (-v/4):=by
    filter_upwards [eventually_ge_atTop (1:ℝ),htTail,ht,hδ,hE,hB] with v hv hTail htv hδv hEv hBv
    have hv0:0≤v:=by linarith
    have hv2:1≤v^2:=by nlinarith
    have htp:0<t v:=(Real.exp_pos _).trans_le htv
    have hδu:δ v≤2*Cδ*v^2*Real.exp (-(49:ℝ)/100*v):=by
      calc
        _≤Cδ*(1+v^2)*Real.exp (-(49:ℝ)/100*v):=hδv.2
        _≤_:=mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hCδ (sub_nonneg.mpr hv2)]) (Real.exp_nonneg _)
    have hδsq:(δ v)^2≤(2*Cδ*v^2*Real.exp (-(49:ℝ)/100*v))^2:=
      pow_le_pow_left₀ hδv.1 hδu 2
    have hδtail:δ v*Real.exp (-(η/2)*r v)≤
        2*Cδ*v^2*Real.exp (-(49:ℝ)/100*v)*Real.exp (-v):=
      mul_le_mul hδu hTail (Real.exp_nonneg _) (by positivity)
    have h1:(2*Cδ*v^2*Real.exp (-(49:ℝ)/100*v))^2/
        Real.exp (-v/2)≤4*Cδ^2*v^4*Real.exp (-v/4):=by
      rw [show (2*Cδ*v^2*Real.exp (-(49:ℝ)/100*v))^2/
          Real.exp (-v/2)=4*Cδ^2*v^4*Real.exp (-(12:ℝ)/25*v) by
        calc
          _=4*Cδ^2*v^4*(Real.exp (-(49:ℝ)/100*v)^2/Real.exp (-v/2)):=by ring
          _=_:=by
            rw [←Real.exp_nat_mul,←Real.exp_sub]
            congr 1 <;> push_cast <;> ring]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    have h2:2*Cδ*v^2*Real.exp (-(49:ℝ)/100*v)*Real.exp (-v)/
        Real.exp (-v/2)≤2*Cδ*v^4*Real.exp (-v/4):=by
      rw [show 2*Cδ*v^2*Real.exp (-(49:ℝ)/100*v)*Real.exp (-v)/
          Real.exp (-v/2)=2*Cδ*v^2*Real.exp (-(99:ℝ)/100*v) by
        calc
          _=2*Cδ*v^2*(Real.exp (-(49:ℝ)/100*v)*Real.exp (-v)/Real.exp (-v/2)):=by ring
          _=_:=by rw [←Real.exp_add,←Real.exp_sub]; congr 1 <;> ring]
      have hp:v^2≤v^4:=by nlinarith only [mul_le_mul_of_nonneg_right hv2 (sq_nonneg v)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (by positivity)
    have hEu:E v/t v≤CE*(4*Cδ^2+2*Cδ)*v^4*Real.exp (-v/4):=by
      calc
        _≤E v/Real.exp (-v/2):=div_le_div_of_nonneg_left hEv.1 (Real.exp_pos _) htv
        _≤CE*((2*Cδ*v^2*Real.exp (-(49:ℝ)/100*v))^2+
          2*Cδ*v^2*Real.exp (-(49:ℝ)/100*v)*Real.exp (-v))/Real.exp (-v/2):=
          div_le_div_of_nonneg_right (hEv.2.trans (mul_le_mul_of_nonneg_left (add_le_add hδsq hδtail) hCE)) (Real.exp_nonneg _)
        _≤_:=by
          rw [mul_div_assoc,add_div]
          apply (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCE).trans
          ring_nf
          exact le_rfl
    have hδu':δ v≤2*Cδ*v^2*Real.exp (-v/4):=hδu.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
    have hTail':Real.exp (-(η/2)*r v)≤v^2*Real.exp (-v/4):=by
      calc
        _≤Real.exp (-v):=hTail
        _≤Real.exp (-v/4):=Real.exp_le_exp.mpr (by linarith)
        _≤_:=le_mul_of_one_le_left (Real.exp_nonneg _) hv2
    refine ⟨div_nonneg hEv.1 htp.le,hEu,hBv.1,?_⟩
    exact hBv.2.trans ((mul_le_mul_of_nonneg_left (add_le_add hδu' hTail') hCB).trans (by ring_nf; exact le_rfl))
  constructor
  · have hu: Tendsto (fun v:ℝ=>CE*(4*Cδ^2+2*Cδ)*(v^12*Real.exp (-v/4))) atTop (𝓝 0):=by
      have he : ∀v:ℝ,-(1/4:ℝ)*v=-v/4:=by intro v;ring
      simpa only [he,mul_zero] using
        (actualOldNativePolyExpLimit432 12 (1/4) (by norm_num)).const_mul (CE*(4*Cδ^2+2*Cδ))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [hbounds,eventually_ge_atTop (0:ℝ)] with v hv hv0
      exact mul_nonneg (by positivity) hv.1
    · filter_upwards [hbounds,eventually_ge_atTop (0:ℝ)] with v hv hv0
      convert mul_le_mul_of_nonneg_left hv.2.1 (show 0≤v^8 by positivity) using 1 <;> ring
  · have hu: Tendsto (fun v:ℝ=>CB*(2*Cδ+1)*(v^10*Real.exp (-v/4))) atTop (𝓝 0):=by
      have he : ∀v:ℝ,-(1/4:ℝ)*v=-v/4:=by intro v;ring
      simpa only [he,mul_zero] using
        (actualOldNativePolyExpLimit432 10 (1/4) (by norm_num)).const_mul (CB*(2*Cδ+1))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [hbounds,eventually_ge_atTop (0:ℝ)] with v hv hv0
      exact mul_nonneg (by positivity) hv.2.2.1
    · filter_upwards [hbounds,eventually_ge_atTop (0:ℝ)] with v hv hv0
      convert mul_le_mul_of_nonneg_left hv.2.2.2 (show 0≤v^8 by positivity) using 1 <;> ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDelayedLogTail432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDelayedWeakScaleBudgets432
