import WeightedHeatRows

/-! Literal Paper's linked fine/coarse Wilson H, its occupied and
complement projector, and |H|=H polarity H. Exponential weighted row
budgets on each admitted gauge fiber, derived from owner's actual
finite propagation and spectral-gap analytic projector proof. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat
open Paper Matrix
open YM.CF YM.CF.Lat
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder
attribute [local instance] YM.CF.opCStarAlgebra
variable {N:ℕ+}
variable (cut:Paper.Lattice N) (U:Paper.GaugeField N)

def actualH : FieldOp N := Paper.hermitianWilson cut U
def actualPi : FieldOp N := projector (actualH cut U)
def actualQ : FieldOp N := 1-actualPi cut U
def actualAbs : FieldOp N := actualH cut U*polarity (actualH cut U)

theorem actual_safe (h:Regular U) : Safe (actualH cut U) := by
  unfold actualH
  rw [←Paper.hermitian_is cut U]
  exact band Paper.adjointHom U cut (Paper.plaq_regular U h)

theorem H_stops (p q:Component N) (hd:1<dist p q) : actualH cut U p q=0 := by
  have hh := (Hlocal Paper.adjointHom cut).stops U p q hd
  rw [Paper.hermitian_is] at hh
  exact hh

theorem H_entry_bound (h:Regular U) (p q:Component N) : ‖actualH cut U p q‖≤13 :=
  (norm_entry _ _ _).trans (Paper.step02 cut U h).2.1

def baseRate : ℝ := -(Real.log rho)/2
def sigma : ℝ := baseRate/2

theorem baseRate_pos : 0<baseRate := by
  unfold baseRate
  have hp := Real.log_neg rho_pos rho_lt
  linarith

theorem sigma_pos : 0<sigma := half_pos baseRate_pos

theorem Pi_entry_near (h:Regular U) (p q:Component N) : ‖actualPi cut U p q‖≤1 :=
  (norm_entry _ _ _).trans (IsStarProjection.norm_le _ (actual_safe cut U h).projection)

theorem Pi_entry_far (h:Regular U) (p q:Component N) (hd:2≤dist p q) :
    ‖actualPi cut U p q‖≤256*rho^(dist p q/2-1) := by
  unfold actualPi actualH
  rw [←Paper.hermitian_is]
  apply (locality Paper.adjointHom cut U (Paper.plaq_regular U h) p q (dist p q/2-1)).1
  change 1+(dist p q/2-1)*2<dist p q
  omega

def PiConstant : ℝ := 256*Real.exp (3*baseRate)

theorem Pi_point_decay (h:Regular U) (p q:Component N) :
    ‖actualPi cut U p q‖≤PiConstant*Real.exp (-baseRate*dist p q) := by
  have hb := baseRate_pos
  by_cases hd:2≤dist p q
  · let k := dist p q/2-1
    have hk : (dist p q:ℝ)≤2*(k:ℝ)+3 := by exact_mod_cast (show dist p q≤2*k+3 from by dsimp [k]; omega)
    apply (Pi_entry_far cut U h p q hd).trans
    change 256*rho^k≤_
    unfold PiConstant
    rw [mul_assoc,←Real.exp_add,←Real.exp_log rho_pos,←Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have he : Real.log rho= -2*baseRate := by unfold baseRate; ring
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hk hb.le]
  · have hh : (dist p q:ℝ)≤1 := by exact_mod_cast (show dist p q≤1 from by omega)
    apply (Pi_entry_near cut U h p q).trans
    unfold PiConstant
    rw [mul_assoc,←Real.exp_add]
    have hE: 0≤3*baseRate-baseRate*dist p q := by nlinarith [mul_le_mul_of_nonneg_left hh hb.le]
    have h1:1≤Real.exp (3*baseRate+ -baseRate*dist p q) := Real.one_le_exp (by linarith)
    nlinarith

def HCost : ℝ := (12*(2*1+1)^4*13)*Real.exp sigma
def PiCost : ℝ := PiConstant*volumeCost sigma
def AbsCost : ℝ := HCost*(2*PiCost+1)

theorem HCost_nonneg : 0≤HCost := by unfold HCost; positivity
theorem PiCost_nonneg : 0≤PiCost := by
  unfold PiCost PiConstant
  exact mul_nonneg (by positivity) (volumeCost_nonneg _)
theorem AbsCost_nonneg : 0≤AbsCost := by
  unfold AbsCost
  nlinarith [mul_nonneg HCost_nonneg (show 0≤2*PiCost+1 from by linarith [PiCost_nonneg])]

theorem H_row_bound (h:Regular U) : RowBound sigma HCost (actualH cut U) := by
  intro p
  unfold rowCost
  calc
    _ ≤ ∑ q:Component N,if dist p q≤1 then 13*Real.exp sigma else 0 := by
      apply Finset.sum_le_sum
      intro q _
      by_cases hq:dist p q≤1
      · rw [if_pos hq,mul_comm]
        have he : weight sigma p q≤Real.exp sigma := by
          unfold weight
          apply Real.exp_le_exp.mpr
          have hd:(dist p q:ℝ)≤1 := by exact_mod_cast hq
          nlinarith [mul_le_mul_of_nonneg_left hd sigma_pos.le]
        exact mul_le_mul (H_entry_bound cut U h p q) he (weight_pos _ _ _).le (by norm_num)
      · simp [if_neg hq,H_stops cut U p q (lt_of_not_ge hq)]
    _ = ((ball p 1).card:ℝ)*(13*Real.exp sigma) := by
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      rfl
    _≤HCost := by
      unfold HCost
      have hh := ball_card p 1
      have hh' : ((ball p 1).card:ℝ)≤12*(2*1+1)^4 := by exact_mod_cast hh
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hh' (show 0≤13*Real.exp sigma by positivity)

theorem Pi_row_bound (h:Regular U) : RowBound sigma PiCost (actualPi cut U) := by
  unfold PiCost
  exact row_decay_volume sigma_pos (by unfold PiConstant; positivity)
    (fun p q=>by rw [show sigma+sigma=baseRate by unfold sigma; ring]; exact Pi_point_decay cut U h p q)

theorem Q_row_bound (h:Regular U) : RowBound sigma (1+PiCost) (actualQ cut U) := by
  unfold actualQ
  have hh := row_smul (Pi_row_bound cut U h) (-1:ℝ)
  have hc := row_add (row_one (N:=N) sigma) hh
  simpa [sub_eq_add_neg] using hc

theorem Abs_row_bound (h:Regular U) : RowBound sigma AbsCost (actualAbs cut U) := by
  have hp : polarity (actualH cut U)= (2:ℝ)•actualPi cut U-1 := by
    unfold actualPi projector
    module
  unfold actualAbs AbsCost
  rw [hp,sub_eq_add_neg]
  have hh := row_smul (row_one (N:=N) sigma) (-1:ℝ)
  have hp' := row_smul (Pi_row_bound cut U h) (2:ℝ)
  have hP := row_add hp' hh
  have hP' : RowBound sigma (2*PiCost+1) ((2:ℝ)•actualPi cut U-(1:FieldOp N)) := by
    simpa [sub_eq_add_neg] using hP
  have hA := row_product sigma_pos.le (show 0≤2*PiCost+1 from by linarith [PiCost_nonneg])
    (H_row_bound cut U h) hP'
  simpa [sub_eq_add_neg] using hA

#print axioms actual_safe
#print axioms H_stops
#print axioms Pi_point_decay
#print axioms H_row_bound
#print axioms Pi_row_bound
#print axioms Q_row_bound
#print axioms Abs_row_bound
end Step18Aux.LocalHeat
