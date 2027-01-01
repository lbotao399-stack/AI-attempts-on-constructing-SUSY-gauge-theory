import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Explicit before-coupling constants for the exact original relative
chart source. Set A=2 max(δfine,W0) t, NOT a weaker stage threshold
which need not be O(t). Choose cchart depending on L,K,δfine,W0,
then the coupling/threshold t. -/
namespace Step17Source.Occupied.Marked
noncomputable section
def actualBroadChartD432(L K:ℕ):ℕ:=2*L+2*K+2
def actualBroadChartF432(L K:ℕ)(d w:ℝ):ℝ:=
  6*(2*max d w)*(2*((actualBroadChartD432 L K:ℕ):ℝ)+2)
def actualBroadChartC432(L K:ℕ)(d w:ℝ):ℝ:=
  1+(Real.pi/2)*((8*(L:ℝ)+1+50*(K:ℝ))*actualBroadChartF432 L K d w+2*max d w)
def actualBroadChartT432(L K:ℕ)(d w δF:ℝ):ℝ:=
  min (min 1 δF/(2*(1+3*(K:ℝ)*actualBroadChartF432 L K d w)))
    (Real.pi/(8*actualBroadChartC432 L K d w))
theorem actualOldNativeBroadChartScaleChoice432(L K:ℕ)(d w δF t:ℝ)
    (hd:0<d)(hw:0<w)(hF:0<δF)(ht:0<t)
    (htsmall:t≤actualBroadChartT432 L K d w δF):
    let A:=2*max d w*t
    let δ:=6*A*(2*((actualBroadChartD432 L K:ℕ):ℝ)+2)
    let cchart:=actualBroadChartC432 L K d w
    0<d*t ∧ 0<w*t ∧ 2*(d*t)≤A ∧ 2*(w*t)≤A ∧
    3*(K:ℝ)*δ<1 ∧ 3*(K:ℝ)*δ<δF ∧
    0<cchart*t ∧ (Real.pi/2)*((8*(L:ℝ)+1)*δ+50*(K:ℝ)*δ+A)≤cchart*t ∧
    2*(cchart*t)<Real.pi/2:=by
  dsimp only
  let F:=actualBroadChartF432 L K d w
  let C:=actualBroadChartC432 L K d w
  have hmax:0<max d w:=hd.trans_le (le_max_left _ _)
  have hF0:0≤F:=by unfold F actualBroadChartF432; positivity
  have hC:0<C:=by unfold C actualBroadChartC432; positivity
  have hδ:6*(2*max d w*t)*(2*((actualBroadChartD432 L K:ℕ):ℝ)+2)=F*t:=by
    unfold F actualBroadChartF432
    ring
  have hA:2*(d*t)≤2*max d w*t:=by
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left d w) ht.le) (by norm_num:0≤(2:ℝ))).trans_eq (by ring)
  have hB:2*(w*t)≤2*max d w*t:=by
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right d w) ht.le) (by norm_num:0≤(2:ℝ))).trans_eq (by ring)
  have ht1:t≤min 1 δF/(2*(1+3*(K:ℝ)*F)):=htsmall.trans (min_le_left _ _)
  have ht2:t≤Real.pi/(8*C):=htsmall.trans (min_le_right _ _)
  have hp:0<2*(1+3*(K:ℝ)*F):=by positivity
  have hmul: t*(2*(1+3*(K:ℝ)*F))≤min 1 δF:=(le_div_iff₀ hp).mp ht1
  have hsmall0:3*(K:ℝ)*(F*t)<1:=by
    have h1:=hmul.trans (min_le_left (1:ℝ) δF)
    nlinarith
  have hsmallF:3*(K:ℝ)*(F*t)<δF:=by
    have h1:=hmul.trans (min_le_right (1:ℝ) δF)
    nlinarith
  have hch:(Real.pi/2)*((8*(L:ℝ)+1)*(F*t)+50*(K:ℝ)*(F*t)+2*max d w*t)≤C*t:=by
    change (Real.pi/2)*((8*(L:ℝ)+1)*(F*t)+50*(K:ℝ)*(F*t)+2*max d w*t)≤
      (1+(Real.pi/2)*((8*(L:ℝ)+1+50*(K:ℝ))*F+2*max d w))*t
    nlinarith
  have hseam:2*(C*t)<Real.pi/2:=by
    have h:= (le_div_iff₀ (show 0<8*C by positivity)).mp ht2
    nlinarith [Real.pi_pos]
  rw [hδ]
  exact ⟨mul_pos hd ht,mul_pos hw ht,hA,hB,hsmall0,hsmallF,mul_pos hC ht,hch,hseam⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBroadChartScaleChoice432
