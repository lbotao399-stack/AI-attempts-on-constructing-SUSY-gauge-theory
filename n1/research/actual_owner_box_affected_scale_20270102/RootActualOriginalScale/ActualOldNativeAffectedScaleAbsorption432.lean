import ActualOldNativeAffectedComponentAbsorption432
import ActualOldNativeMacroScaleLimit432

/-! Original p38 scale table and p118 absorption. Put
v=log(gbar^{-2}); ω=exp((log v)^2), T=gbar^{49/50}. The exact
t upper comparison and localization r=O(v²) imply
(2 floorρ+1)^4 t/T→0 for any actual ρ≤r. No changed exponents,
no field-specific estimate, and fixed comparison constants. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Filter Topology Asymptotics

theorem actualOldNativeLogSquareExpAbsorption432:
    Tendsto (fun v:ℝ=>v^8*Real.exp ((Real.log v)^2-v/100)) atTop (𝓝 0):=by
  have h:=isLittleO_log_rpow_rpow_atTop (s:=1) (2:ℝ) (by norm_num)
  have he:=h.bound (c:=(1:ℝ)/200) (by norm_num)
  have hu:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (8:ℝ) ((1:ℝ)/200) (by norm_num)
  have hu':Tendsto (fun v:ℝ=>v^8*Real.exp (-((1:ℝ)/200)*v)) atTop (𝓝 0):=by
    simpa [Real.rpow_natCast] using hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu'
  · exact Filter.Eventually.of_forall (fun _=>by positivity)
  · filter_upwards [he,eventually_ge_atTop (1:ℝ)] with v hv h1
    have hv0:0≤v:=by linarith
    have hs:(Real.log v)^2≤(1:ℝ)/200*v:=by
      have hlog:0≤Real.log v:=Real.log_nonneg h1
      simpa [Real.rpow_natCast,Real.rpow_one,abs_of_nonneg hv0,abs_of_nonneg (pow_nonneg hlog 2)] using hv
    apply mul_le_mul_of_nonneg_left _ (by positivity :0≤v^8)
    apply Real.exp_le_exp.mpr
    linarith

theorem actualOldNativeAffectedLogCoordinate432:
    Tendsto (fun x:ℝ=>Real.log (x^(-2:ℝ))) (𝓝[>] 0) atTop:=by
  have h:=Real.tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg (show (-2:ℝ)<0 by norm_num)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (Real.log_rpow (show 0<x from hx) (-2:ℝ)).symm

theorem actualOldNativeAffectedScaleAbsorption432(r t ρ:ℝ→ℝ)(Cr Ct C:ℝ)
    (hCr:0≤Cr)(hCt:0≤Ct)(hC:0≤C)
    (hr:∀ᶠ x in 𝓝[>] (0:ℝ),r x≤Cr*(Real.log (x^(-2:ℝ)))^2)
    (ht:∀ᶠ x in 𝓝[>] (0:ℝ),0≤t x∧t x≤Ct*x*Real.exp ((Real.log (Real.log (x^(-2:ℝ))))^2))
    (hρ:∀ᶠ x in 𝓝[>] (0:ℝ),0≤ρ x∧ρ x≤r x):
    Tendsto (fun x:ℝ=>24*C*((2*⌊ρ x⌋₊+1:ℕ):ℝ)^4*(t x/x^((49:ℝ)/50))) (𝓝[>] 0) (𝓝 0):=by
  let v:=fun x:ℝ=>Real.log (x^(-2:ℝ))
  have hv:Tendsto v (𝓝[>] 0) atTop:=actualOldNativeAffectedLogCoordinate432
  let D:ℝ:=24*C*Ct*(2*Cr+1)^4
  have hu:=((actualOldNativeLogSquareExpAbsorption432.comp hv)).const_mul D
  have hu':Tendsto (fun x:ℝ=>D*((v x)^8*Real.exp ((Real.log (v x))^2-v x/100))) (𝓝[>] 0) (𝓝 0):=by
    simpa [Function.comp_def] using hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu'
  · filter_upwards [self_mem_nhdsWithin,ht] with x hx htx
    have hxp:0<x:=hx
    exact mul_nonneg (by positivity) (div_nonneg htx.1 (Real.rpow_nonneg hxp.le _))
  · filter_upwards [self_mem_nhdsWithin,hr,ht,hρ,hv.eventually_ge_atTop 1] with x hx hrx htx hρx hvx
    have hxp:0<x:=hx
    have hT:0<x^((49:ℝ)/50):=Real.rpow_pos_of_pos hxp _
    have hv0:0≤v x:=by linarith
    have hr' :r x≤Cr*(v x)^2:=hrx
    have ht' :t x≤Ct*x*Real.exp ((Real.log (v x))^2):=htx.2
    have hb:((2*⌊ρ x⌋₊+1:ℕ):ℝ)≤(2*Cr+1)*(v x)^2:=by
      have hfloor:(⌊ρ x⌋₊:ℝ)≤ρ x:=Nat.floor_le hρx.1
      push_cast
      nlinarith [pow_le_pow_left₀ (show 0≤(1:ℝ) by norm_num) hvx 2]
    have he:x/x^((49:ℝ)/50)=Real.exp (-v x/100):=by
      have hV:v x=(-2:ℝ)*Real.log x:=Real.log_rpow hxp _
      calc
        _=x^(1:ℝ)/x^((49:ℝ)/50):=by rw [Real.rpow_one]
        _=x^((1:ℝ)-49/50):=(Real.rpow_sub hxp _ _).symm
        _=_:=by
          rw [hV,Real.rpow_def_of_pos hxp]
          congr 1
          ring
    have htDiv:t x/x^((49:ℝ)/50)≤Ct*Real.exp ((Real.log (v x))^2-v x/100):=by
      calc
        _≤(Ct*x*Real.exp ((Real.log (v x))^2))/x^((49:ℝ)/50):=div_le_div_of_nonneg_right ht' hT.le
        _=Ct*(x/x^((49:ℝ)/50))*Real.exp ((Real.log (v x))^2):=by ring
        _=_:=by rw [he,mul_assoc,←Real.exp_add]; congr 1 <;> congr 1 <;> ring
    have hPow:((2*⌊ρ x⌋₊+1:ℕ):ℝ)^4≤(((2*Cr+1)*(v x)^2)^4):=
      pow_le_pow_left₀ (by positivity) hb 4
    calc
      _≤24*C*(((2*Cr+1)*(v x)^2)^4)*(t x/x^((49:ℝ)/50)):=by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by positivity)) (div_nonneg htx.1 hT.le)
      _≤24*C*(((2*Cr+1)*(v x)^2)^4)*(Ct*Real.exp ((Real.log (v x))^2-v x/100)):=
        mul_le_mul_of_nonneg_left htDiv (by positivity)
      _=_:=by dsimp [D];ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLogSquareExpAbsorption432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffectedLogCoordinate432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffectedScaleAbsorption432
