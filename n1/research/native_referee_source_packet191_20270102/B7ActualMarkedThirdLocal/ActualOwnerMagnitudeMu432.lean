import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
noncomputable section
def actualOwnerMagnitudeMu432 (cdc bf κmin W Lfc Lnc:ℝ):ℝ:=min (cdc/8) (min (bf/(8*(Lfc+1))) (κmin*W/(4*(Lnc+1))))
theorem actualOwnerMagnitudeMuPrices432 (cdc bf κmin κ W Lfc Lnc t tc:ℝ)
    (hcdc:0<cdc)(hbf:0<bf)(hκmin:0<κmin)(hκ:κmin≤κ)(hW:0<W)(hLfc:0≤Lfc)(hLnc:0≤Lnc)(ht:0<t)(hRatio:(1/2:ℝ)≤tc/t):
    let μ:=actualOwnerMagnitudeMu432 cdc bf κmin W Lfc Lnc
    0<μ ∧ μ*t≤cdc*tc/4 ∧ μ*(2*Lfc)≤bf/4 ∧ μ*(Lnc/W)≤κ/4:=by
  intro μ
  have hμ:0<μ:=by dsimp [μ,actualOwnerMagnitudeMu432]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hM:μ≤cdc/8:=min_le_left _ _
  have hF:μ≤bf/(8*(Lfc+1)):=(min_le_right _ _).trans (min_le_left _ _)
  have hN:μ≤κmin*W/(4*(Lnc+1)):=(min_le_right _ _).trans (min_le_right _ _)
  have hTc: (1/2:ℝ)*t≤tc:=(le_div_iff₀ ht).1 hRatio
  have hF':μ*(8*(Lfc+1))≤bf:=(le_div_iff₀ (by positivity)).1 hF
  have hN':μ*(4*(Lnc+1))≤κmin*W:=(le_div_iff₀ (by positivity)).1 hN
  refine ⟨hμ,?_,?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right hM ht.le,mul_le_mul_of_nonneg_left hTc hcdc.le]
  · nlinarith only [hF',hμ.le]
  · calc
      μ*(Lnc/W)=(μ*Lnc)/W:=by ring
      _≤κmin/4:=(div_le_iff₀ hW).2 (by nlinarith only [hN',hμ.le])
      _≤κ/4:=by linarith only [hκ]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOwnerMagnitudeMuPrices432
