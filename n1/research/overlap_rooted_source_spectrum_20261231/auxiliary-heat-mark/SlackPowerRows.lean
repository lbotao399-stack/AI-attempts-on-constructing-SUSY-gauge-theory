import ActualHeatLocalSuppression

/-! Every power of the actual slack has finite propagation two per
power and norm ≤ rho^k. Keep both spatial and power damping, instead
of exponentiating a typically huge one-step row bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Mark
open Paper Matrix YM.CF YM.CF.Lat
open scoped BigOperators Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
variable {N:ℕ+}

def slackRate : ℝ := Real.exp (-2*sigma)
def slackVolume : ℝ := volumeCost localRate

theorem slackRate_pos : 0<slackRate := Real.exp_pos _
theorem slackRate_lt : slackRate<1 := Real.exp_lt_one_iff.mpr (by linarith [sigma_pos])
theorem slackVolume_nonneg : 0≤slackVolume := volumeCost_nonneg _

theorem localRate_double_le : localRate+localRate≤sigma := by
  unfold localRate dampRate
  have hA := AbsCost_nonneg
  have hd : 0<4*AbsCost+2 := by linarith
  apply le_of_mul_le_mul_right _ hd
  field_simp [ne_of_gt hd]
  nlinarith [sigma_pos]

theorem localRate_le_sigma : localRate≤sigma := by linarith [localRate_double_le,localRate_pos]

theorem row_mono_rate {s t C:ℝ} (hst:s≤t) {A:FieldOp N}
    (h:RowBound t C A) : RowBound s C A := by
  intro p
  apply le_trans _ (h p)
  unfold rowCost
  apply Finset.sum_le_sum
  intro q _
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold weight
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst (by positivity))

theorem col_mono_rate {s t C:ℝ} (hst:s≤t) {A:FieldOp N}
    (h:ColBound t C A) : ColBound s C A := by
  intro p
  apply le_trans _ (h p)
  apply Finset.sum_le_sum
  intro q _
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold weight
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst (by positivity))

theorem slack_power_support (cut:Paper.Lattice N) (U:GaugeField N) (k:ℕ)
    (p q:Component N) (h:2*k<dist p q) : (slack (actualH cut U)^k) p q=0 := by
  have hr := Hlocal Paper.adjointHom cut
  have hs : Strict (fun V=>slack (frame Paper.adjointHom V cut).H) 2 := by
    have he := (Strict.unit _).sb ((hr.powers 2).scale (1/256))
    rw [mul_one] at he
    exact he
  have hk := (hs.powers k).stops U p q (by change k*2<dist p q; omega)
  simp only [Paper.hermitian_is] at hk
  exact hk

theorem slack_power_self (cut:Paper.Lattice N) (U:GaugeField N) (h:Regular U) (k:ℕ) :
    IsSelfAdjoint (slack (actualH cut U)^k) := by
  have hh := (actual_safe cut U h).self
  have hs : IsSelfAdjoint (slack (actualH cut U)) := by
    unfold slack
    change star ((1:FieldOp N)-(1/256:ℝ)•actualH cut U^2)=_
    rw [star_sub,star_one,StarModule.star_smul,star_pow,hh.star_eq]
    rfl
  exact hs.pow k

theorem slack_power_point (cut:Paper.Lattice N) (U:GaugeField N) (h:Regular U) (k:ℕ)
    (p q:Component N) :
    ‖(slack (actualH cut U)^k) p q‖≤slackRate^k*Real.exp (-(localRate+localRate)*dist p q) := by
  by_cases hh:2*k<dist p q
  · rw [slack_power_support cut U k p q hh,norm_zero]
    exact mul_nonneg (pow_nonneg slackRate_pos.le _) (Real.exp_nonneg _)
  have hq : (dist p q:ℝ)≤2*k := by exact_mod_cast (show dist p q≤2*k from by omega)
  have h₀ := (norm_entry (slack (actualH cut U)^k) p q).trans
    ((norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) (actual_safe cut U h).good _))
  apply h₀.trans
  have hr : Real.log rho= -4*sigma := by unfold sigma baseRate; ring
  unfold slackRate
  rw [←Real.exp_log rho_pos,←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,hr]
  apply Real.exp_le_exp.mpr
  have h1 := mul_le_mul_of_nonneg_right localRate_double_le (show 0≤(dist p q:ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hq sigma_pos.le
  nlinarith

theorem slack_power_rows (cut:Paper.Lattice N) (U:GaugeField N) (h:Regular U) (k:ℕ) :
    RowBound localRate (slackVolume*slackRate^k) (slack (actualH cut U)^k) := by
  have h' := row_decay_volume localRate_pos (pow_nonneg slackRate_pos.le k) (slack_power_point cut U h k)
  simpa [slackVolume,mul_comm] using h'

theorem slack_power_cols (cut:Paper.Lattice N) (U:GaugeField N) (h:Regular U) (k:ℕ) :
    ColBound localRate (slackVolume*slackRate^k) (slack (actualH cut U)^k) :=
  row_to_col (slack_power_rows cut U h k) (slack_power_self cut U h k)

#print axioms slack_power_support
#print axioms slack_power_self
#print axioms slack_power_rows
#print axioms slack_power_cols
end Step18Aux.LocalHeat.Mark
