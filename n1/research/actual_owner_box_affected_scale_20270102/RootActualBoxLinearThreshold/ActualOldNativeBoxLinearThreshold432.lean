import ActualOldNativeRawFrameBoxBound432
import Mathlib.Tactic
/-! The literal centered T0 roster has p=2(J+3)L+1 and admissible
dimensionless box K=2J+9. If the actual raw Cn is chosen 4p (or below
the displayed linear cap), the exact old frame coefficient has
O(L^-1) fine source column and O(L³) receiver row, before periods.
No claim this choice is already installed in all original schedules. -/
namespace Step17Source.Occupied.Marked
noncomputable section

def actualOldT0BoxK432(J:ℕ):ℕ:=2*J+9
def actualOldT0BoxP432(J L:ℕ):ℕ:=2*((J+3)*L)+1
theorem actualOldT0BoxSize432(J L:ℕ)(hL:1≤L):
    actualOldT0BoxP432 J L+2*L≤actualOldT0BoxK432 J*L:=by
  unfold actualOldT0BoxP432 actualOldT0BoxK432
  nlinarith
def actualOldT0BoxCnCap432(J:ℕ):ℝ:=8*(J:ℝ)+28
theorem actualOldT0BoxCnLinear432(J L:ℕ)(hL:1≤L):
    (4*(actualOldT0BoxP432 J L:ℝ))≤actualOldT0BoxCnCap432 J*(L:ℝ):=by
  unfold actualOldT0BoxP432 actualOldT0BoxCnCap432
  push_cast
  have hl:(1:ℝ)≤(L:ℝ):=by exact_mod_cast hL
  linarith

def actualOldT0BoxPriceConstant432(J:ℕ)(δQ:ℝ):ℝ:=
  let K:=actualOldT0BoxK432 J
  4*(2/δQ)*(520*(K:ℝ)^2+2*(K:ℝ)*actualOldT0BoxCnCap432 J+4*(K:ℝ))

theorem actualOldT0BoxCoefficientLinear432(J L:ℕ)(δQ Cn:ℝ)(hL:1≤L)(hδQ:0<δQ)
    (hCn:0≤Cn)(hCap:Cn≤actualOldT0BoxCnCap432 J*(L:ℝ)):
    let K:=actualOldT0BoxK432 J
    let k:=4*(2/δQ)*(2*actualOldFrameBoxConstant432 K Cn+4*(K:ℝ))*((L:ℝ)^2)⁻¹
    0≤k ∧ k≤actualOldT0BoxPriceConstant432 J δQ/(L:ℝ):=by
  dsimp only
  let K:=actualOldT0BoxK432 J
  let C:=actualOldT0BoxCnCap432 J
  have hl:(1:ℝ)≤(L:ℝ):=by exact_mod_cast hL
  have hl0:0<(L:ℝ):=by positivity
  have hK:0≤(K:ℝ):=by positivity
  have hA:0≤4*(2/δQ):=by positivity
  have hf:2*actualOldFrameBoxConstant432 K Cn+4*(K:ℝ)≤
      (520*(K:ℝ)^2+2*(K:ℝ)*C+4*(K:ℝ))*(L:ℝ):=by
    unfold actualOldFrameBoxConstant432
    have hCn':(K:ℝ)*Cn≤(K:ℝ)*(C*(L:ℝ)):=mul_le_mul_of_nonneg_left hCap hK
    have hk2:520*(K:ℝ)^2+4*(K:ℝ)≤(520*(K:ℝ)^2+4*(K:ℝ))*(L:ℝ):=
      le_mul_of_one_le_right (by positivity) hl
    nlinarith only [hCn',hk2]
  constructor
  · unfold actualOldFrameBoxConstant432
    positivity
  · calc
      _≤4*(2/δQ)*((520*(K:ℝ)^2+2*(K:ℝ)*C+4*(K:ℝ))*(L:ℝ))*((L:ℝ)^2)⁻¹:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hA) (by positivity)
      _=actualOldT0BoxPriceConstant432 J δQ/(L:ℝ):=by
        unfold actualOldT0BoxPriceConstant432
        dsimp [K,C]
        field_simp [ne_of_gt hl0,ne_of_gt hδQ] <;> ring

theorem actualOldT0BoxRowsColsLinear432(J L:ℕ)(δQ Cn:ℝ)(hL:1≤L)(hδQ:0<δQ)(hCn:0≤Cn)
    (hCap:Cn≤actualOldT0BoxCnCap432 J*(L:ℝ)):
    let K:=actualOldT0BoxK432 J
    let k:=4*(2/δQ)*(2*actualOldFrameBoxConstant432 K Cn+4*(K:ℝ))*((L:ℝ)^2)⁻¹
    let C:=actualOldT0BoxPriceConstant432 J δQ
    18*k*(2*((K+2:ℕ):ℝ)+1)^4≤(18*C*(2*((K+2:ℕ):ℝ)+1)^4)/(L:ℝ) ∧
    k*(6*(L:ℝ)^4*(2*((K+2:ℕ):ℝ)+1)^4)≤
      (6*C*(2*((K+2:ℕ):ℝ)+1)^4)*(L:ℝ)^3:=by
  dsimp only
  let K:=actualOldT0BoxK432 J
  let C:=actualOldT0BoxPriceConstant432 J δQ
  have hl0:0<(L:ℝ):=by exact_mod_cast (show 0<L by omega)
  have h:= (actualOldT0BoxCoefficientLinear432 J L δQ Cn hL hδQ hCn hCap).2
  constructor
  · calc
      _≤18*(C/(L:ℝ))*(2*((K+2:ℕ):ℝ)+1)^4:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) (by positivity)
      _=_:=by ring
  · calc
      _≤(C/(L:ℝ))*(6*(L:ℝ)^4*(2*((K+2:ℕ):ℝ)+1)^4):=
        mul_le_mul_of_nonneg_right h (by positivity)
      _=_:=by field_simp [ne_of_gt hl0] <;> ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldT0BoxSize432
#print axioms Step17Source.Occupied.Marked.actualOldT0BoxRowsColsLinear432
