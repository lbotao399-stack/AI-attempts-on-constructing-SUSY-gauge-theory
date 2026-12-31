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

end XuGap
