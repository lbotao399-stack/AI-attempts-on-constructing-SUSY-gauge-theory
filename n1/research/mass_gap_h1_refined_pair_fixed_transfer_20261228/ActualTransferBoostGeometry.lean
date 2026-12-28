import XuGap.BoostGeometry
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace XuGap
theorem actualTransferBoost_time (E:ℝ) (he:0<E) (he':E≤1) {k:Momentum} {τ:ℝ}
    (hk:‖k‖≤τ):|boostTime E k|≤τ/E:=by
  have h (i:Fin 4):|k i|≤τ:=(by rw [←Real.norm_eq_abs];exact (PiLp.norm_apply_le k i).trans hk)
  obtain ⟨a,b⟩:=boost_coeff he he'
  obtain ⟨u,v⟩:=abs_le.mp (h 0)
  obtain ⟨w,z⟩:=abs_le.mp (h 3)
  rw [one_div] at a b
  unfold boostTime
  rw [div_eq_mul_inv _ E,div_eq_mul_inv τ E]
  apply abs_le.mpr
  constructor
  · linarith [mul_le_mul_of_nonneg_left u b,mul_le_mul_of_nonneg_left w a]
  · linarith [mul_le_mul_of_nonneg_left v b,mul_le_mul_of_nonneg_left z a]
theorem actualTransferBoost_input (t:ℝ) (ht:0<t) (ht':t≤1) {p:Momentum} {L:ℝ}
    (hc:|p 3|≤p 0) (hp:p 0≤L):
    0≤boostTime t p∧boostTime t p≤L/t:=by
  obtain ⟨hl,hr⟩:=abs_le.mp hc
  constructor
  · unfold boostTime
    have h:0≤p 0+p 3:=by linarith
    have g:0≤p 0-p 3:=by linarith
    positivity
  · have h:=mul_le_mul_of_nonneg_left hr (boost_coeff ht ht').1
    have g:=div_le_div_of_nonneg_right hp ht.le
    unfold boostTime
    rw [div_eq_mul_inv _ t,div_eq_mul_inv L t]
    rw [div_eq_mul_inv _ t,div_eq_mul_inv L t] at g
    rw [one_div] at h
    linarith
theorem actualTransferBoost_input_ratio {E s L:ℝ} (hE:0<E) (hs:0<s) (h: E*s≤1)
    {p:Momentum} (hc:|p 3|≤p 0) (hp:p 0≤E*L):
    0≤boostTime (E*s) p∧boostTime (E*s) p≤L/s:=by
  have hb:=actualTransferBoost_input (E*s) (mul_pos hE hs) h hc hp
  have heq:(E*L)/(E*s)=L/s:=by field_simp;ring
  simpa only [heq] using hb
theorem actualTransferBoost_time_fixed {E s R:ℝ} (he:0<E) (hs:0<s) (h:E*s≤1)
    {k:Momentum} (hk:‖k‖≤R*(E*s)):
    |boostTime (E*s) k|≤R:=by
  have hb:=actualTransferBoost_time (E*s) (mul_pos he hs) h hk
  rwa [mul_div_cancel_right₀ R (mul_pos he hs).ne'] at hb
#print axioms XuGap.actualTransferBoost_time
#print axioms XuGap.actualTransferBoost_input
#print axioms XuGap.actualTransferBoost_input_ratio
#print axioms XuGap.actualTransferBoost_time_fixed
end XuGap
