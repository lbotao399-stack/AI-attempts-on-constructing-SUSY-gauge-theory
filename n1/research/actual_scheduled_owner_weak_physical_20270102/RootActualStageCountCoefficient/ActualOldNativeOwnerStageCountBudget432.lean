import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
noncomputable section
/-- Fixed stage reserve from the original §7.2 printed p38 threshold table:
both physical t and t' are positive and 1/2 ≤ t'/t ≤ 2.
The smaller count coefficient is chosen before periods. -/
def actualOldNativeOwnerCountCoefficient432(cd bf κmin cdc δ W:ℝ)(Kinc:ℕ):ℝ:=
  min (min (cd*δ^2/4) (bf/4)) (min (κmin*W^2/4) (cdc/16))/(Kinc+1:ℝ)
theorem actualOldNativeOwnerStageCountBudget432
    (cd bf κmin κ cdc δ W t tc:ℝ)(Kinc:ℕ)
    (hcd:0<cd)(hbf:0<bf)(hκmin:0<κmin)(hκ:κmin≤κ)(hcdc:0<cdc)
    (hδ:0<δ)(hW:0<W)(ht:0<t)(hRatio:(1/2:ℝ)≤tc/t):
    let c:=actualOldNativeOwnerCountCoefficient432 cd bf κmin cdc δ W Kinc
    0<c ∧ c*(Kinc+1:ℝ)≤cd*δ^2/4 ∧ c*(Kinc+1:ℝ)≤bf/4 ∧
    c*(Kinc+1:ℝ)≤κ*W^2/4 ∧ c*(Kinc+1:ℝ)*t^2≤cdc/4*tc^2:=by
  dsimp [actualOldNativeOwnerCountCoefficient432]
  let a:=min (min (cd*δ^2/4) (bf/4)) (min (κmin*W^2/4) (cdc/16))
  have ha:0<a:=by dsimp [a];exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hd:0<(Kinc+1:ℝ):=by positivity
  have hcancel:(a/(Kinc+1:ℝ))*(Kinc+1:ℝ)=a:=by field_simp
  have hWc:a≤cd*δ^2/4:=(min_le_left _ _).trans (min_le_left _ _)
  have hFc:a≤bf/4:=(min_le_left _ _).trans (min_le_right _ _)
  have hBc:a≤κmin*W^2/4:=(min_le_right _ _).trans (min_le_left _ _)
  have hCc:a≤cdc/16:=(min_le_right _ _).trans (min_le_right _ _)
  have htc:t/2≤tc:=by nlinarith only [(le_div_iff₀ ht).mp hRatio]
  have hsq:(t/2)^2≤tc^2:=pow_le_pow_left₀ (by positivity) htc 2
  change 0<a/(Kinc+1:ℝ) ∧ _ ∧ _ ∧ _ ∧ _
  rw [hcancel]
  refine ⟨div_pos ha hd,hWc,hFc,?_,?_⟩
  · exact hBc.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hκ (sq_nonneg W)) (by norm_num))
  · calc
      _≤(cdc/16)*t^2:=mul_le_mul_of_nonneg_right hCc (sq_nonneg t)
      _=cdc/4*(t/2)^2:=by ring
      _≤_:=mul_le_mul_of_nonneg_left hsq (by positivity)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerStageCountBudget432
