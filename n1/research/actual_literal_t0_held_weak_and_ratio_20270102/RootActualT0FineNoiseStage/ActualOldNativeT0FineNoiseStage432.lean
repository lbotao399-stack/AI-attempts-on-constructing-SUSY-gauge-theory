import ActualOldNativeBoxLinearThreshold432
import ActualOldNativeFineNoiseStageBudget432
namespace Step17Source.Occupied.Marked
noncomputable section
/-- Exact T0 box constant, with the original capped member-frame Cn,
gives the local value reserve's affected fine/noise numerical terms.
Choose L and W against the fixed before-period numerators only. -/
theorem actualOldNativeT0FineNoiseStage432
    (J L:ℕ)(δQ Cn QB C cd cdc bf κ κmin Ecap ECcap BcolN bc W:ℝ)
    (hL:1≤L)(hδQ:0<δQ)(hCn:0≤Cn)(hCnCap:Cn≤actualOldT0BoxCnCap432 J*(L:ℝ))
    (hQB:0≤QB)(hC:0≤C)(hcd:0≤cd)(hcdc:0≤cdc)(hbf:0<bf)(hκmin:0<κmin)(hκle:κmin≤κ)
    (he:0≤Ecap)(hec:0≤ECcap)(hBN:0≤BcolN)(hbc:0≤bc)(hbcCap:bc≤cdc/8)(hW:0<W)
    (hLChoice:16*(C*(3*QB*(Real.sqrt cd+Ecap)+(Real.sqrt cdc+ECcap)*
      (18*actualOldT0BoxPriceConstant432 J δQ*(2*((actualOldT0BoxK432 J+2:ℕ):ℝ)+1)^4))+
      (cdc/4)*(18*actualOldT0BoxPriceConstant432 J δQ*(2*((actualOldT0BoxK432 J+2:ℕ):ℝ)+1)^4))≤(L:ℝ)*bf)
    (hWChoice:8*(C*(3*BcolN*Real.sqrt κ+(Real.sqrt cdc+ECcap)*1458)+(cdc/4)*1458)≤κmin*W):
    let K:=actualOldT0BoxK432 J
    let k:=4*(2/δQ)*(2*actualOldFrameBoxConstant432 K Cn+4*(K:ℝ))*((L:ℝ)^2)⁻¹
    let Lfc:=18*k*(2*((K+2:ℕ):ℝ)+1)^4
    let Cf:=C*(3*(QB/(L:ℝ)^2)*(Real.sqrt cd+Ecap)+(Real.sqrt cdc+ECcap)*Lfc)+2*bc*Lfc
    let Cnprice:=C*(3*BcolN*Real.sqrt κ+(Real.sqrt cdc+ECcap)*1458)+2*bc*1458
    0≤k ∧ 0≤Cf ∧ 0≤Cnprice ∧ Cf≤bf/16 ∧ Cnprice/(2*W)≤κ/16:=by
  intro K k Lfc Cf Cnprice
  let Z:=18*actualOldT0BoxPriceConstant432 J δQ*(2*((K+2:ℕ):ℝ)+1)^4
  have hk:0≤k:=(actualOldT0BoxCoefficientLinear432 J L δQ Cn hL hδQ hCn hCnCap).1
  have hLf:Lfc≤Z/(L:ℝ):=(actualOldT0BoxRowsColsLinear432 J L δQ Cn hL hδQ hCn hCnCap).1
  have hZ:0≤Z:=by unfold Z actualOldT0BoxPriceConstant432 actualOldT0BoxCnCap432;positivity
  have hLfc:0≤Lfc:=by unfold Lfc;positivity
  exact ⟨hk,actualOldNativeFineNoiseStageBudget432 (L:ℝ) QB Z C cd cdc bf κ κmin Ecap ECcap BcolN Lfc bc W
    (by exact_mod_cast hL) hQB hZ hC hcd hcdc hbf hκmin hκle he hec hBN hLfc hbc hbcCap hLf hW hLChoice hWChoice⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeT0FineNoiseStage432
