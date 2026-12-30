import RootedProjectorDiff

/-! Exact first difference of the actual sign, occupied projector and
absolute Wilson operator. Every bound is linear in the one marked
H difference; no eigenvector derivative, spectral-crossing claim or
translation-invariant gauge field is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Mark
open Paper Matrix YM.CF
open scoped BigOperators Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
variable {N:ℕ+}

def slackDiffCost : ℝ := 2*HCost/256
def signDiffCost : ℝ := (HCost*derivativeSeriesCost*slackDiffCost+seriesCost)/16
def PiDiffCost : ℝ := signDiffCost/2
def AbsDiffCost : ℝ := HCost*signDiffCost+(2*PiCost+1)

theorem slackDiffCost_nonneg : 0≤slackDiffCost := by unfold slackDiffCost; positivity [HCost_nonneg]
theorem signDiffCost_nonneg : 0≤signDiffCost := by
  unfold signDiffCost
  positivity [HCost_nonneg,derivativeSeriesCost_nonneg,slackDiffCost_nonneg,seriesCost_nonneg]
theorem PiDiffCost_nonneg : 0≤PiDiffCost := by unfold PiDiffCost; positivity [signDiffCost_nonneg]
theorem AbsDiffCost_nonneg : 0≤AbsDiffCost := by unfold AbsDiffCost; positivity [HCost_nonneg,signDiffCost_nonneg,PiCost_nonneg]

theorem H_rows_local (cut:Paper.Lattice N) (U:GaugeField N) (h:Regular U) :
    RowBound localRate HCost (actualH cut U) :=
  row_mono_rate localRate_le_sigma (H_row_bound cut U h)

theorem H_cols_local (cut:Paper.Lattice N) (U:GaugeField N) (h:Regular U) :
    ColBound localRate HCost (actualH cut U) :=
  row_to_col (H_rows_local cut U h) (actual_safe cut U h).self

theorem sign_rows_local (cut:Paper.Lattice N) (U:GaugeField N) (h:Regular U) :
    RowBound localRate (2*PiCost+1) (polarity (actualH cut U)) := by
  have he : polarity (actualH cut U)= (2:ℝ)•actualPi cut U-1 := by
    unfold actualPi projector; module
  rw [he,sub_eq_add_neg]
  have h1 := row_smul (row_mono_rate localRate_le_sigma (Pi_row_bound cut U h)) (2:ℝ)
  have h2 := row_smul (row_one (N:=N) localRate) (-1:ℝ)
  simpa using row_add h1 h2

theorem actual_slack_diff_root (cut:Paper.Lattice N) (U V:GaugeField N) (hU:Regular U) (hV:Regular V)
    (a:Component N) :
    rootCost localRate a (slack (actualH cut U)-slack (actualH cut V))≤
      slackDiffCost*rootCost localRate a (actualH cut U-actualH cut V) := by
  let A := actualH cut U
  let B := actualH cut V
  let Δ := A-B
  have he : slack A-slack B=(-1/256:ℝ)•(A*Δ+Δ*B) := by
    unfold slack Δ
    rw [mul_sub,sub_mul]
    simp only [pow_two,smul_add,smul_sub,neg_div,neg_smul]
    abel
  rw [show slack (actualH cut U)-slack (actualH cut V)=slack A-slack B by rfl,he,root_smul,
    show |(-1/256:ℝ)|=1/256 by norm_num]
  have h1 := root_mul_left localRate_pos.le a Δ (H_cols_local cut U hU)
  have h2 := root_mul_right localRate_pos.le a Δ (H_rows_local cut V hV)
  apply (mul_le_mul_of_nonneg_left ((root_add _ a _ _).trans (add_le_add h1 h2)) (by norm_num)).trans
  unfold slackDiffCost
  change _≤2*HCost/256*rootCost localRate a Δ
  ring_nf
  exact le_rfl

theorem actual_sign_diff_root (cut:Paper.Lattice N) (U V:GaugeField N) (hU:Regular U) (hV:Regular V)
    (a:Component N) :
    rootCost localRate a (polarity (actualH cut U)-polarity (actualH cut V))≤
      signDiffCost*rootCost localRate a (actualH cut U-actualH cut V) := by
  let A := actualH cut U
  let B := actualH cut V
  let Δ := A-B
  have he : polarity A-polarity B=(1/16:ℝ)•(A*(rsEval A-rsEval B)+Δ*rsEval B) := by
    unfold polarity Δ
    simp only [smul_mul_assoc,mul_sub,sub_mul,smul_add,smul_sub]
    abel
  rw [show polarity (actualH cut U)-polarity (actualH cut V)=polarity A-polarity B by rfl,
    he,root_smul,show |(1/16:ℝ)|=1/16 by norm_num]
  have h1 := root_mul_left localRate_pos.le a (rsEval A-rsEval B) (H_cols_local cut U hU)
  have h2 := root_mul_right localRate_pos.le a Δ (rsEval_rows cut V hV)
  have h3 := (rsEval_root_diff cut U V hU hV a).trans
    (mul_le_mul_of_nonneg_left (actual_slack_diff_root cut U V hU hV a) derivativeSeriesCost_nonneg)
  have h4 := h1.trans (mul_le_mul_of_nonneg_left h3 HCost_nonneg)
  apply (mul_le_mul_of_nonneg_left ((root_add _ a _ _).trans (add_le_add h4 h2)) (by norm_num)).trans
  unfold signDiffCost
  change _≤(HCost*derivativeSeriesCost*slackDiffCost+seriesCost)/16*rootCost localRate a Δ
  ring_nf
  exact le_rfl

theorem actual_Pi_diff_root (cut:Paper.Lattice N) (U V:GaugeField N) (hU:Regular U) (hV:Regular V)
    (a:Component N) :
    rootCost localRate a (actualPi cut U-actualPi cut V)≤
      PiDiffCost*rootCost localRate a (actualH cut U-actualH cut V) := by
  have he : actualPi cut U-actualPi cut V=
      (1/2:ℝ)•(polarity (actualH cut U)-polarity (actualH cut V)) := by
    unfold actualPi projector
    simp only [smul_sub,smul_add]
    abel
  rw [he,root_smul,show |(1/2:ℝ)|=1/2 by norm_num]
  unfold PiDiffCost
  apply (mul_le_mul_of_nonneg_left (actual_sign_diff_root cut U V hU hV a) (by norm_num)).trans
  ring_nf
  exact le_rfl

theorem actual_Abs_diff_root (cut:Paper.Lattice N) (U V:GaugeField N) (hU:Regular U) (hV:Regular V)
    (a:Component N) :
    rootCost localRate a (actualAbs cut U-actualAbs cut V)≤
      AbsDiffCost*rootCost localRate a (actualH cut U-actualH cut V) := by
  let A := actualH cut U
  let B := actualH cut V
  let Δ := A-B
  have he : actualAbs cut U-actualAbs cut V=A*(polarity A-polarity B)+Δ*polarity B := by
    unfold actualAbs A B Δ
    noncomm_ring
  rw [he]
  have h1 := root_mul_left localRate_pos.le a (polarity A-polarity B) (H_cols_local cut U hU)
  have h2 := root_mul_right localRate_pos.le a Δ (sign_rows_local cut V hV)
  have h3 := h1.trans (mul_le_mul_of_nonneg_left (actual_sign_diff_root cut U V hU hV a) HCost_nonneg)
  apply ((root_add _ a _ _).trans (add_le_add h3 h2)).trans
  unfold AbsDiffCost
  change _≤(HCost*signDiffCost+(2*PiCost+1))*rootCost localRate a Δ
  ring_nf
  exact le_rfl

#print axioms actual_slack_diff_root
#print axioms actual_sign_diff_root
#print axioms actual_Pi_diff_root
#print axioms actual_Abs_diff_root
end Step18Aux.LocalHeat.Mark
