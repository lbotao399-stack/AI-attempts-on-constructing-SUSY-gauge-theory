import ActualHeatExcitationTensors

/-! A mark has one actual component anchor. The following absolute
two-leg cost is summable about that anchor, rather than the volume. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Mark
open Paper Matrix Filter NormedSpace
open scoped BigOperators Matrix.Norms.L2Operator Topology
variable {N:ℕ+}

def rootCost (s:ℝ) (a:Component N) (A:FieldOp N) : ℝ :=
  ∑ p,∑ q,weight s a p*weight s a q*‖A p q‖

theorem root_nonneg (s:ℝ) (a:Component N) (A:FieldOp N) : 0≤rootCost s a A := by
  unfold rootCost
  exact Finset.sum_nonneg fun p _=>Finset.sum_nonneg fun q _=>mul_nonneg (mul_nonneg (weight_pos s a p).le (weight_pos s a q).le) (norm_nonneg _)

theorem root_zero (s:ℝ) (a:Component N) : rootCost s a (0:FieldOp N)=0 := by
  simp [rootCost]

theorem root_add (s:ℝ) (a:Component N) (A B:FieldOp N) :
    rootCost s a (A+B)≤rootCost s a A+rootCost s a B := by
  unfold rootCost
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q _
  simp only [Matrix.add_apply,←mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by unfold weight; positivity)

theorem root_smul (s:ℝ) (a:Component N) (A:FieldOp N) (c:ℝ) :
    rootCost s a (c•A)= |c| * rootCost s a A := by
  unfold rootCost
  simp_rw [Finset.mul_sum, Matrix.smul_apply,norm_smul,Real.norm_eq_abs]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem root_sub (s:ℝ) (a:Component N) (A B:FieldOp N) :
    rootCost s a (A-B)≤rootCost s a A+rootCost s a B := by
  rw [sub_eq_add_neg]
  have h := root_add s a A (-B)
  have hB := root_smul s a B (-1)
  simpa using h.trans_eq (congrArg (rootCost s a A+·) (by simpa using hB))

theorem root_mul_right {s C:ℝ} (hs:0≤s) (a:Component N) (A:FieldOp N) {B:FieldOp N}
    (h : RowBound s C B) : rootCost s a (A*B)≤rootCost s a A*C := by
  calc
    rootCost s a (A*B)≤∑ p,∑ q,∑ r,(weight s a p*weight s a r*‖A p r‖)*(weight s r q*‖B r q‖) := by
      unfold rootCost
      apply Finset.sum_le_sum
      intro p _
      apply Finset.sum_le_sum
      intro q _
      rw [Matrix.mul_apply]
      calc
        _ ≤ (weight s a p*weight s a q)*∑ r,‖A p r*B r q‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by unfold weight; positivity)
        _ = ∑ r,(weight s a p*weight s a q)*(‖A p r‖*‖B r q‖) := by simp_rw [norm_mul,Finset.mul_sum]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro r _
          calc
            _≤(weight s a p*(weight s a r*weight s r q))*(‖A p r‖*‖B r q‖) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (weight_triangle hs a r q) (weight_pos s a p).le) (by positivity)
            _=_ := by ring
    _=∑ p,∑ r,(weight s a p*weight s a r*‖A p r‖)*rowCost s r B := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
      simp_rw [rowCost,Finset.mul_sum]
    _≤∑ p,∑ r,(weight s a p*weight s a r*‖A p r‖)*C := by
      apply Finset.sum_le_sum
      intro p _
      exact Finset.sum_le_sum fun r _=>mul_le_mul_of_nonneg_left (h r) (by unfold weight; positivity)
    _=_ := by simp_rw [rootCost,Finset.sum_mul]

theorem root_star (s:ℝ) (a:Component N) (A:FieldOp N) :
    rootCost s a (star A)=rootCost s a A := by
  unfold rootCost
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [Matrix.star_apply,norm_star]
  ring

theorem root_mul_left {s C:ℝ} (hs:0≤s) (a:Component N) {A:FieldOp N} (B:FieldOp N)
    (h : ColBound s C A) : rootCost s a (A*B)≤C*rootCost s a B := by
  have hr := root_mul_right hs a (star B) (star_row_col.mpr h)
  rwa [←star_mul,root_star,root_star,mul_comm] at hr

theorem root_sum {ι:Type*} (s:ℝ) (a:Component N) (X:ι→FieldOp N) (t:Finset ι) :
    rootCost s a (∑ i∈t,X i)≤∑ i∈t,rootCost s a (X i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [root_zero]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (root_add s a (X i) _).trans (add_le_add_right ih _)

theorem root_continuous (s:ℝ) (a:Component N) : Continuous (rootCost s a) := by
  unfold rootCost; fun_prop

theorem root_tsum {s:ℝ} (a:Component N) {A:ℕ→FieldOp N} {C:ℕ→ℝ} (hA:Summable A) (hC:Summable C)
    (h:∀ k,rootCost s a (A k)≤C k) : rootCost s a (∑' k,A k)≤∑' k,C k := by
  have hl := (root_continuous s a).continuousAt.tendsto.comp hA.hasSum.tendsto_sum_nat
  exact le_of_tendsto_of_tendsto' hl hC.hasSum.tendsto_sum_nat fun n =>
    (root_sum s a A (Finset.range n)).trans (Finset.sum_le_sum fun k _=>h k)

#print axioms root_mul_right
#print axioms root_mul_left
#print axioms root_tsum
end Step18Aux.LocalHeat.Mark
