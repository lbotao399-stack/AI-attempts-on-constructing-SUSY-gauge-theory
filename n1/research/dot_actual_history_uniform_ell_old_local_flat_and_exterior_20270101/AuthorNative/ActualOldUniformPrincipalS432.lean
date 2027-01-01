import ActualOldUniformPoleAnalyticCore432
import ActualHistoryUniformPrincipalBounds432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
theorem actualOldDiagonalHistoryUniformSUpper432 (steps:List ActualOrdinaryHistoryStep)
    (p:HistMomentum)(hp:ActualHistoryNumericalCube432 p):
    ‖(actualOldDiagonalHistory432 steps).s p‖≤100*Real.exp 10:=by
  let C:=actualHistCumulative432 steps
  let P:=C.width
  have hC:=actualOrdinaryBareCumulativePrincipal432 steps
  have hP:0<(P:ℝ):=by exact_mod_cast hC.pos
  have hP1:(1:ℝ)≤P:=by exact_mod_cast (show 1≤P from hC.pos)
  have hpn:∀i,‖p i‖≤5:=by
    intro i
    calc
      _≤|(p i).re|+|(p i).im|:=Complex.norm_le_abs_re_add_abs_im _
      _≤_:=by linarith [(hp i).1,(hp i).2,Real.pi_lt_four]
  let q:=histScale P p
  have hqn:∀i,‖q i‖≤5/(P:ℝ):=by
    intro i
    dsimp [q,histScale]
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hpn i) hP.le
  have hq:∀i,‖histQ q i‖≤(5/(P:ℝ))*Real.exp 5:=by
    intro i
    have hh:‖q i‖≤5:=(hqn i).trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
    exact (actualHistQNormLipschitz432 q i).trans
      (mul_le_mul (hqn i) (Real.exp_le_exp.mpr hh) (Real.exp_pos _).le (by positivity))
  have hq':∀i,‖histQstar q i‖≤(5/(P:ℝ))*Real.exp 5:=by
    intro i
    have hh:‖(-q) i‖≤5:=by simp; exact (hqn i).trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
    unfold histQstar
    exact (actualHistQNormLipschitz432 (-q) i).trans
      (mul_le_mul (by simpa using hqn i) (Real.exp_le_exp.mpr hh) (Real.exp_pos _).le (by positivity))
  rw [actualOldHistorySourceEqual432,hC.s]
  change ‖(P:ℂ)^2*histDelta q‖≤_
  rw [norm_mul,norm_pow,Complex.norm_natCast]
  unfold histDelta
  calc
    _≤(P:ℝ)^2*(∑i:Fin 4,‖histQ q i*histQstar q i‖):=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _≤(P:ℝ)^2*(∑i:Fin 4,((5/(P:ℝ))*Real.exp 5)^2):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul,pow_two]
      exact mul_le_mul (hq i) (hq' i) (norm_nonneg _) (by positivity)
    _=_:=by
      simp [nsmul_eq_mul,pow_two,←Real.exp_add]
      rw [show Real.exp 10 = Real.exp 5 * Real.exp 5 by rw [←Real.exp_add]; norm_num]
      field_simp [hP.ne'] <;> ring


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldDiagonalHistoryUniformSUpper432
