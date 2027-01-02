import ActualOldNativeDelayedOwnerPriceAbsorption432
/-! Literal original fixed coupling band g comparable to gbar, v =
log(gbar^-2), t=g exp((log v)^2). True positive fixed lower band
constant is eventually absorbed by S, yielding the exact lower t bound
needed in delayed weak price division. No identification g=gbar. -/
namespace Step17Source.Occupied.Marked
open Filter Topology
noncomputable section

theorem actualOldNativeDelayedFixedBandScale432(g t:ℝ→ℝ)(cg Cg:ℝ)
    (hc:0<cg)(hC:0≤Cg)
    (hg:∀ᶠ v in atTop,cg*Real.exp (-v/2)≤g v∧g v≤Cg*Real.exp (-v/2))
    (ht:∀ᶠ v in atTop,t v=g v*Real.exp ((Real.log v)^2)):
    ∀ᶠ v in atTop,Real.exp (-v/2)≤t v∧
      t v≤Cg*Real.exp (-v/2)*Real.exp ((Real.log v)^2):=by
  have hlog: Tendsto Real.log atTop atTop:=Real.tendsto_log_atTop
  have hpow:Tendsto (fun x:ℝ=>x^2) atTop atTop:=tendsto_pow_atTop (by norm_num)
  have hS:Tendsto (fun v:ℝ=>Real.exp ((Real.log v)^2)) atTop atTop:=
    Real.tendsto_exp_atTop.comp (hpow.comp hlog)
  filter_upwards [hg,ht,hS.eventually_ge_atTop cg⁻¹] with v hgv htv hSv
  have hcg:1≤cg*Real.exp ((Real.log v)^2):=by
    have h:=mul_le_mul_of_nonneg_left hSv hc.le
    simpa [hc.ne'] using h
  rw [htv]
  constructor
  · calc
      _≤(cg*Real.exp ((Real.log v)^2))*Real.exp (-v/2):=
        le_mul_of_one_le_left (Real.exp_nonneg _) hcg
      _=(cg*Real.exp (-v/2))*Real.exp ((Real.log v)^2):=by ring
      _≤_:=mul_le_mul_of_nonneg_right hgv.1 (Real.exp_nonneg _)
  · exact mul_le_mul_of_nonneg_right hgv.2 (Real.exp_nonneg _)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDelayedFixedBandScale432
