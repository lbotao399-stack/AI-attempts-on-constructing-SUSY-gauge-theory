import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
noncomputable section
/-- With the original sender bounds QB/L² and Lfc≤Z/L, fix the
block size and then noise threshold before the coupling-band limit.
The exact conservative Box coefficient is O(L^-1), not O(L^-2). -/
theorem actualOldNativeFineNoiseStageBudget432
    (L QB Z C cd cdc bf κ κmin Ecap ECcap BcolN Lfc bc W:ℝ)
    (hL:1≤L)(hQB:0≤QB)(hZ:0≤Z)(hC:0≤C)
    (hcd:0≤cd)(hcdc:0≤cdc)(hbf:0<bf)(hκmin:0<κmin)(hκle:κmin≤κ)
    (he:0≤Ecap)(hec:0≤ECcap)(hBN:0≤BcolN)(hLfc:0≤Lfc)(hbc:0≤bc)(hbcCap:bc≤cdc/8)
    (hLf: Lfc≤Z/L)(hW:0<W)
    (hLChoice:16*(C*(3*QB*(Real.sqrt cd+Ecap)+(Real.sqrt cdc+ECcap)*Z)+(cdc/4)*Z)≤L*bf)
    (hWChoice:8*(C*(3*BcolN*Real.sqrt κ+(Real.sqrt cdc+ECcap)*1458)+(cdc/4)*1458)≤κmin*W):
    let Cf:=C*(3*(QB/L^2)*(Real.sqrt cd+Ecap)+(Real.sqrt cdc+ECcap)*Lfc)+2*bc*Lfc
    let Cn:=C*(3*BcolN*Real.sqrt κ+(Real.sqrt cdc+ECcap)*1458)+2*bc*1458
    0≤Cf ∧ 0≤Cn ∧ Cf≤bf/16 ∧ Cn/(2*W)≤κ/16:=by
  dsimp only
  have hLp:0<L:=by linarith
  have hκ:0≤κ:=hκmin.le.trans hκle
  have hBsub:QB/L^2≤QB/L:=by
    apply div_le_div_of_nonneg_left hQB hLp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL) hLp.le]
  have hb:2*bc≤cdc/4:=by linarith only [hbcCap]
  refine ⟨by positivity,by positivity,?_,?_⟩
  · calc
      _≤C*(3*(QB/L)*(Real.sqrt cd+Ecap)+(Real.sqrt cdc+ECcap)*(Z/L))+(cdc/4)*(Z/L):=by
        gcongr <;> linarith
      _=(C*(3*QB*(Real.sqrt cd+Ecap)+(Real.sqrt cdc+ECcap)*Z)+(cdc/4)*Z)/L:=by ring
      _≤bf/16:=(div_le_iff₀ hLp).2 (by nlinarith only [hLChoice])
  · have hN:C*(3*BcolN*Real.sqrt κ+(Real.sqrt cdc+ECcap)*1458)+2*bc*1458≤
        C*(3*BcolN*Real.sqrt κ+(Real.sqrt cdc+ECcap)*1458)+(cdc/4)*1458:=by linarith only [hb]
    apply (div_le_iff₀ (show 0<2*W by positivity)).2
    nlinarith only [hN,hWChoice,mul_le_mul_of_nonneg_right hκle hW.le]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFineNoiseStageBudget432
