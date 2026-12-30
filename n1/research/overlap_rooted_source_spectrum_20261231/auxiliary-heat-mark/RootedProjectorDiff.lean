import RootedMarkRows
import SlackPowerRows

/-! An exact single difference of actual Wilson projectors. The mark
is inserted once into a noncommuting power at every possible location.
The factor k (not a volume multiplicity) is summable. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Mark
open Paper Matrix YM.CF
open scoped BigOperators Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
variable {N:ℕ+}

theorem pow_difference (A B:FieldOp N) (k:ℕ) :
    A^(k+1)-B^(k+1)=∑ i∈Finset.range (k+1),A^i*(A-B)*B^(k-i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have he : A^(k+1+1)-B^(k+1+1)=(A^(k+1)-B^(k+1))*B+A^(k+1)*(A-B) := by
      rw [pow_succ A (k+1),pow_succ B (k+1)]
      noncomm_ring
    rw [he,ih,Finset.sum_mul,Nat.sub_self,pow_zero,mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have h : i≤k := by simpa using (Finset.mem_range.mp hi)
    rw [show k+1-i=k-i+1 by omega,pow_succ]
    rw [mul_assoc]

theorem slack_diff_power_root (cut:Paper.Lattice N) (U V:GaugeField N) (hU:Regular U) (hV:Regular V)
    (a:Component N) (k:ℕ) :
    let A := slack (actualH cut U)
    let B := slack (actualH cut V)
    rootCost localRate a (A^(k+1)-B^(k+1))≤
      (k+1:ℝ)*slackVolume^2*slackRate^k*rootCost localRate a (A-B) := by
  dsimp only
  let A := slack (actualH cut U)
  let B := slack (actualH cut V)
  change rootCost localRate a (A^(k+1)-B^(k+1))≤_
  rw [pow_difference]
  apply (root_sum _ _ _ _).trans
  calc
    _≤∑ i∈Finset.range (k+1),slackVolume^2*slackRate^k*rootCost localRate a (A-B) := by
      apply Finset.sum_le_sum
      intro i hi
      have hl := root_mul_left localRate_pos.le a (A-B) (slack_power_cols cut U hU i)
      have hr := root_mul_right localRate_pos.le a (A^i*(A-B)) (slack_power_rows cut V hV (k-i))
      have hh : 0≤slackVolume*slackRate^(k-i) := mul_nonneg slackVolume_nonneg (pow_nonneg slackRate_pos.le _)
      apply hr.trans
      apply (mul_le_mul_of_nonneg_right hl hh).trans
      have he : i+(k-i)=k := by have := Finset.mem_range.mp hi; omega
      have hp : slackRate^i*slackRate^(k-i)=slackRate^k := by rw [←pow_add,he]
      apply le_of_eq
      calc
        _=slackVolume^2*(slackRate^i*slackRate^(k-i))*rootCost localRate a (A-B) := by ring
        _=_ := by rw [hp]
    _=_ := by simp [nsmul_eq_mul]; ring

def seriesCost : ℝ := ∑' k:ℕ,slackVolume*slackRate^k
def derivativeSeriesCost : ℝ := ∑' k:ℕ,(k:ℝ)*slackVolume^2*slackRate^(k-1)

theorem seriesCost_summable : Summable (fun k:ℕ=>slackVolume*slackRate^k) :=
  (summable_geometric_of_lt_one slackRate_pos.le slackRate_lt).mul_left slackVolume

theorem derivativeSeriesCost_summable : Summable (fun k:ℕ=>(k:ℝ)*slackVolume^2*slackRate^(k-1)) := by
  apply (summable_nat_add_iff 1).mp
  have h := summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1 (r:=slackRate) (by rw [Real.norm_eq_abs,abs_of_pos slackRate_pos]; exact slackRate_lt)
  have h' := (h.add (summable_geometric_of_lt_one slackRate_pos.le slackRate_lt)).mul_left (slackVolume^2)
  refine h'.congr ?_
  intro k
  simp only [pow_one,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  ring

theorem seriesCost_nonneg : 0≤seriesCost := tsum_nonneg fun _=>mul_nonneg slackVolume_nonneg (pow_nonneg slackRate_pos.le _)
theorem derivativeSeriesCost_nonneg : 0≤derivativeSeriesCost := tsum_nonneg fun k=>mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg _)) (pow_nonneg slackRate_pos.le _)

theorem rsEval_rows (cut:Paper.Lattice N) (U:GaugeField N) (h:Regular U) :
    RowBound localRate seriesCost (rsEval (actualH cut U)) := by
  have hs := (rs_sum ((actual_safe cut U h).good.trans_lt rho_lt)).summable
  apply row_tsum hs seriesCost_summable
  intro k
  have h1 := row_smul (slack_power_rows cut U h k) (SignScalar.c k)
  intro p
  apply (h1 p).trans
  have hc := SignScalar.c_norm k
  rw [Real.norm_eq_abs] at hc
  exact mul_le_of_le_one_left (mul_nonneg slackVolume_nonneg (pow_nonneg slackRate_pos.le _)) hc

theorem rsEval_root_diff (cut:Paper.Lattice N) (U V:GaugeField N) (hU:Regular U) (hV:Regular V)
    (a:Component N) :
    rootCost localRate a (rsEval (actualH cut U)-rsEval (actualH cut V))≤
      derivativeSeriesCost*rootCost localRate a (slack (actualH cut U)-slack (actualH cut V)) := by
  let A := actualH cut U
  let B := actualH cut V
  let R := rootCost localRate a (slack A-slack B)
  have hA := (rs_sum ((actual_safe cut U hU).good.trans_lt rho_lt)).summable
  have hB := (rs_sum ((actual_safe cut V hV).good.trans_lt rho_lt)).summable
  change rootCost localRate a (rsEval A-rsEval B)≤derivativeSeriesCost*R
  unfold rsEval derivativeSeriesCost
  rw [←hA.tsum_sub hB,←derivativeSeriesCost_summable.tsum_mul_right]
  apply root_tsum a (hA.sub hB) (derivativeSeriesCost_summable.mul_right R)
  intro k
  cases k with
  | zero => simp [rsTerm,root_zero]
  | succ k =>
    rw [rsTerm,rsTerm,←smul_sub,root_smul]
    have hc := SignScalar.c_norm (k+1)
    rw [Real.norm_eq_abs] at hc
    apply (mul_le_of_le_one_left (root_nonneg ..) hc).trans
    simpa [A,B,R,Nat.cast_add] using slack_diff_power_root cut U V hU hV a k

#print axioms pow_difference
#print axioms slack_diff_power_root
#print axioms seriesCost_summable
#print axioms derivativeSeriesCost_summable
#print axioms rsEval_rows
#print axioms rsEval_root_diff
end Step18Aux.LocalHeat.Mark
