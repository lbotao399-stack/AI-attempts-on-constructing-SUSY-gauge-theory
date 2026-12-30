import ActualHeatVolume
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Absolute weighted row calculus on actual physical component slots.
The operator exp estimate costs the row norm, not the matrix size. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat
open Paper Matrix Filter NormedSpace
open scoped BigOperators Matrix.Norms.L2Operator Topology
variable {N:ℕ+}

def weight (s:ℝ) (p q:Component N) : ℝ := Real.exp (s*dist p q)
def rowCost (s:ℝ) (p:Component N) (A:FieldOp N) : ℝ :=
  ∑ q,weight s p q*‖A p q‖
def RowBound (s M:ℝ) (A:FieldOp N) : Prop := ∀ p,rowCost s p A≤M

theorem weight_pos (s:ℝ) (p q:Component N) : 0<weight s p q := Real.exp_pos _
theorem weight_triangle {s:ℝ} (hs:0≤s) (p q r:Component N) :
    weight s p r≤weight s p q*weight s q r := by
  unfold weight
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h : (dist p r:ℝ)≤dist p q+dist q r := by exact_mod_cast dist_triangle p q r
  nlinarith [mul_le_mul_of_nonneg_left h hs]

theorem row_nonneg (s:ℝ) (p:Component N) (A:FieldOp N) : 0≤rowCost s p A :=
  Finset.sum_nonneg fun q _=>mul_nonneg (weight_pos s p q).le (norm_nonneg _)

theorem row_zero (s:ℝ) : RowBound s 0 (0:FieldOp N) := by
  intro p
  simp [rowCost]

theorem row_one (s:ℝ) : RowBound s 1 (1:FieldOp N) := by
  classical
  intro p
  unfold rowCost
  rw [Finset.sum_eq_single p]
  · simp [weight]
  · intro q _ hq
    rw [Matrix.one_apply_ne hq.symm,norm_zero,mul_zero]
  · simp

theorem row_add {s M K:ℝ} {A B:FieldOp N} (ha:RowBound s M A) (hb:RowBound s K B) :
    RowBound s (M+K) (A+B) := by
  intro p
  calc
    rowCost s p (A+B)≤∑ q,weight s p q*(‖A p q‖+‖B p q‖) :=
      Finset.sum_le_sum fun q _=>mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_pos s p q).le
    _=rowCost s p A+rowCost s p B := by simp_rw [mul_add,Finset.sum_add_distrib,rowCost]
    _≤_ := add_le_add (ha p) (hb p)

theorem row_smul {s M:ℝ} {A:FieldOp N} (ha:RowBound s M A) (a:ℝ) :
    RowBound s (|a| *M) (a•A) := by
  intro p
  calc
    rowCost s p (a•A)=|a| *rowCost s p A := by
      unfold rowCost
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [Matrix.smul_apply,norm_smul,Real.norm_eq_abs]
      ring
    _≤_ := mul_le_mul_of_nonneg_left (ha p) (abs_nonneg _)

theorem row_product {s M K:ℝ} (hs:0≤s) (hK:0≤K) {A B:FieldOp N}
    (ha:RowBound s M A) (hb:RowBound s K B) : RowBound s (M*K) (A*B) := by
  intro p
  calc
    rowCost s p (A*B)≤∑ q,∑ r,(weight s p r*‖A p r‖)*(weight s r q*‖B r q‖) := by
      apply Finset.sum_le_sum
      intro q _
      rw [Matrix.mul_apply]
      calc
        weight s p q*‖∑ r,A p r*B r q‖≤weight s p q*(∑ r,‖A p r*B r q‖) :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (weight_pos s p q).le
        _ = ∑ r,weight s p q*(‖A p r‖*‖B r q‖) := by simp_rw [norm_mul,Finset.mul_sum]
        _≤ _ := by
          apply Finset.sum_le_sum
          intro r _
          calc
            _≤(weight s p r*weight s r q)*(‖A p r‖*‖B r q‖) :=
              mul_le_mul_of_nonneg_right (weight_triangle hs p r q) (by positivity)
            _=_ := by ring
    _=∑ r,(weight s p r*‖A p r‖)*rowCost s r B := by rw [Finset.sum_comm]; simp_rw [rowCost,Finset.mul_sum]
    _≤∑ r,(weight s p r*‖A p r‖)*K :=
      Finset.sum_le_sum fun r _=>mul_le_mul_of_nonneg_left (hb r) (by unfold weight; positivity)
    _=rowCost s p A*K := by simp_rw [rowCost,Finset.sum_mul]
    _≤_ := mul_le_mul_of_nonneg_right (ha p) hK

theorem row_pow {s M:ℝ} (hs:0≤s) (hM:0≤M) {A:FieldOp N} (ha:RowBound s M A) (k:ℕ) :
    RowBound s (M^k) (A^k) := by
  induction k with
  | zero => simpa using row_one (N:=N) s
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact row_product hs hM ih ha

theorem row_finite_sum {ι:Type*} {s:ℝ} (A:ι→FieldOp N) (C:ι→ℝ)
    (t:Finset ι) (h:∀ k∈t,RowBound s (C k) (A k)) :
    RowBound s (∑ k∈t,C k) (∑ k∈t,A k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using row_zero (N:=N) s
  | insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact row_add (h i (Finset.mem_insert_self _ _)) (ih (fun k hk=>h k (Finset.mem_insert_of_mem hk)))

theorem continuous_rowCost (s:ℝ) (p:Component N) : Continuous (rowCost s p) := by
  unfold rowCost
  fun_prop

theorem row_tsum {s:ℝ} {A:ℕ→FieldOp N} {C:ℕ→ℝ} (hA:Summable A) (hC:Summable C)
    (h:∀ k,RowBound s (C k) (A k)) :
    RowBound s (∑' k,C k) (∑' k,A k) := by
  intro p
  have hl := (continuous_rowCost s p).continuousAt.tendsto.comp hA.hasSum.tendsto_sum_nat
  have hr := hC.hasSum.tendsto_sum_nat
  exact le_of_tendsto_of_tendsto' hl hr fun n=>row_finite_sum A C (Finset.range n) (fun k _=>h k) p

theorem row_exp {s M:ℝ} (hs:0≤s) (hM:0≤M) {A:FieldOp N} (ha:RowBound s M A) :
    RowBound s (Real.exp M) (exp A) := by
  have hA := NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) A
  have hC := NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) M
  have hh : ∀ n, RowBound s ((n.factorial:ℝ)⁻¹ • M^n) ((n.factorial:ℝ)⁻¹ • A^n) := by
    intro n
    have hp := row_smul (row_pow hs hM ha n) ((n.factorial:ℝ)⁻¹)
    rw [abs_of_nonneg (by positivity)] at hp
    exact hp
  have hsum := row_tsum hA.summable hC.summable hh
  rw [hA.tsum_eq,hC.tsum_eq,←Real.exp_eq_exp_ℝ] at hsum
  exact hsum

theorem row_entry {s M:ℝ} {A:FieldOp N} (ha:RowBound s M A) (p q:Component N) :
    ‖A p q‖≤M*Real.exp (-s*dist p q) := by
  have h := (Finset.single_le_sum (f:=fun r=>weight s p r*‖A p r‖)
    (fun r _=>mul_nonneg (weight_pos s p r).le (norm_nonneg _)) (Finset.mem_univ q)).trans (ha p)
  calc
    _ ≤ M/(weight s p q) := (le_div_iff₀ (weight_pos s p q)).mpr (by simpa [mul_comm] using h)
    _ = _ := by rw [weight,div_eq_mul_inv,←Real.exp_neg,neg_mul]

theorem row_decay_volume {s M a:ℝ} (ha:0<a) (hM:0≤M) {A:FieldOp N}
    (h:∀ p q,‖A p q‖≤M*Real.exp (-(s+a)*dist p q)) :
    RowBound s (M*volumeCost a) A := by
  intro p
  calc
    rowCost s p A≤∑ q,weight s p q*(M*Real.exp (-(s+a)*dist p q)) :=
      Finset.sum_le_sum fun q _=>mul_le_mul_of_nonneg_left (h p q) (weight_pos s p q).le
    _ = M*∑ q,Real.exp (-a*dist p q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      unfold weight
      rw [←mul_assoc,mul_comm (Real.exp _),mul_assoc,←Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (uniform_torus_volume p ha) hM

#print axioms weight_triangle
#print axioms row_product
#print axioms row_pow
#print axioms row_tsum
#print axioms row_exp
#print axioms row_entry
#print axioms row_decay_volume
end Step18Aux.LocalHeat
