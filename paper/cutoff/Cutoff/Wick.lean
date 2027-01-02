import Cutoff.Derivative

/-! # Anticommutation of right derivatives and contractions -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma derivative_switch (i j : n) (x : Grass n) :
    deriv i (deriv j x) = -deriv j (deriv i x) := by
  induction x using grass_induction with
  | one => simp [deriv_one]
  | add _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy,neg_add]
  | smul c _ hx => rw [map_smul,map_smul,hx,map_smul,map_smul,smul_neg]
  | mul x p hx =>
    rw [deriv_gen,deriv_gen,map_sub,map_sub,deriv_gen,deriv_gen,hx,neg_mul]
    split_ifs <;> (try simp only [map_zero]) <;> abel

def contraction (K : Matrix n n ℂ) (i : n) : Module.End ℂ (Grass n) :=
  ∑ j, K j i • deriv j

omit [DecidableEq n] in
lemma contraction_sum (K : Matrix n n ℂ) (i : n) (x : Grass n) :
    contraction K i x = ∑ j, K j i • deriv j x := by
  simp only [contraction,LinearMap.sum_apply,LinearMap.smul_apply]

lemma contraction_deriv (K : Matrix n n ℂ) (i j : n) (x : Grass n) :
    deriv j (contraction K i x) = -contraction K i (deriv j x) := by
  simp only [contraction_sum,map_sum,map_smul,derivative_switch j,smul_neg,sum_neg_distrib]

lemma contraction_pair (H K : Matrix n n ℂ) (i j : n) (x : Grass n) :
    contraction H j (contraction K i x) = -contraction K i (contraction H j x) := by
  rw [contraction_sum H,contraction_sum H]
  simp only [map_sum,map_smul,contraction_deriv K,smul_neg,sum_neg_distrib]

lemma contraction_gen (K : Matrix n n ℂ) (i j : n) (x : Grass n) :
    contraction K i (x * gen j) = K j i • x - contraction K i x * gen j := by
  simp only [contraction_sum,deriv_gen,smul_sub,smul_ite,smul_zero,sum_sub_distrib,
    sum_ite_eq',mem_univ,if_true,sum_mul,smul_mul_assoc]

end Paper.CutComparison
end

/-! ## Right multiplication with its full alternating contraction -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

def wickLetter (K : Matrix n n ℂ) (i : n) : Module.End ℂ (Grass n) :=
  LinearMap.mulRight ℂ (gen i) + contraction K i

lemma wickLetter_apply (K : Matrix n n ℂ) (i : n) (x : Grass n) :
    wickLetter K i x = x * gen i + contraction K i x := rfl

lemma wickLetter_swap {K : Matrix n n ℂ} (h : Kᵀ = -K) (i j : n) :
    wickLetter K i * wickLetter K j = -(wickLetter K j * wickLetter K i) := by
  have e : K j i = -K i j := congrFun (congrFun h i) j
  apply LinearMap.ext
  intro x
  simp only [LinearMap.neg_apply, Module.End.mul_apply, wickLetter_apply,
    map_add,contraction_gen,e,neg_smul]
  rw [contraction_pair K K j i, mul_assoc,gen_swap j i,mul_neg,mul_assoc]
  abel

def wickVector (K : Matrix n n ℂ) : (n → ℂ) →ₗ[ℂ] Module.End ℂ (Grass n) where
  toFun x := ∑ i, x i • wickLetter K i
  map_add' _ _ := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum,mul_smul]

lemma wickVector_square {K : Matrix n n ℂ} (h : Kᵀ = -K) (x : n → ℂ) :
    wickVector K x * wickVector K x = 0 := by
  have a : wickVector K x * wickVector K x = -(wickVector K x * wickVector K x) := by
    change (∑ i, x i • wickLetter K i) * (∑ j, x j • wickLetter K j) = -_
    conv_rhs => change -((∑ j, x j • wickLetter K j) * (∑ i, x i • wickLetter K i))
    conv_lhs => rw [sum_mul]
    conv_rhs => rw [mul_sum,← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,sum_mul,← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,wickLetter_swap h i j,
      smul_neg,smul_neg,smul_comm]
  have b := eq_neg_iff_add_eq_zero.mp a
  rw [← two_smul ℂ] at b
  exact (smul_eq_zero.mp b).resolve_left two_ne_zero

end Paper.CutComparison
end

/-! ## Ordered Wick transform on the same Grassmann algebra -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]
open MulOpposite
variable {K : Matrix n n ℂ} (h : Kᵀ = -K)

def rightWick : Grass n →ₐ[ℂ] (Module.End ℂ (Grass n))ᵐᵒᵖ :=
  ExteriorAlgebra.lift ℂ ⟨(opLinearEquiv ℂ).toLinearMap.comp (wickVector K),by
    intro x
    change op (wickVector K x) * op (wickVector K x) = 0
    rw [← op_mul,wickVector_square h,op_zero]⟩

lemma rightWick_gen (i : n) : unop (rightWick h (gen i)) = wickLetter K i := by
  rw [rightWick,gen,ExteriorAlgebra.lift_ι_apply]
  change wickVector K (Pi.single i 1) = _
  simp [wickVector, Pi.single_apply, ite_smul]

def wick : Grass n →ₗ[ℂ] Grass n where
  toFun x := unop (rightWick h x) 1
  map_add' _ _ := by rw [map_add,unop_add,LinearMap.add_apply]
  map_smul' _ _ := by rw [map_smul,unop_smul,LinearMap.smul_apply]; rfl

lemma wick_one : wick h 1 = 1 := by
  change unop (rightWick h 1) 1 = _
  rw [map_one (rightWick h),unop_one]
  rfl

lemma wick_step (x : Grass n) (i : n) :
    wick h (x * gen i) = wick h x * gen i + contraction K i (wick h x) := by
  change unop (rightWick h (x * gen i)) 1 = _
  rw [map_mul,unop_mul,rightWick_gen,Module.End.mul_apply,wickLetter_apply]
  rfl

end Paper.CutComparison
end

/-! ## Composition and exact inversion of the ordered contact transform -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {K H : Matrix n n ℂ} (h : Kᵀ = -K) (g : Hᵀ = -H)

lemma deriv_wick (j : n) (x : Grass n) : deriv j (wick h x) = wick h (deriv j x) := by
  induction x using grass_induction with
  | one => simp [wick_one,deriv_one]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | smul z x hx => rw [map_smul,map_smul,hx,map_smul,map_smul]
  | mul x i hx =>
    rw [wick_step,map_add,contraction_deriv,deriv_gen,deriv_gen,map_sub,wick_step,hx]
    split_ifs <;> (try rw [map_zero]) <;> abel

lemma contraction_wick (H : Matrix n n ℂ) (j : n) (x : Grass n) :
    contraction H j (wick h x) = wick h (contraction H j x) := by
  simp only [contraction_sum,map_sum,map_smul,deriv_wick]

lemma wick_compose (x : Grass n) :
    wick h (wick g x) = wick (K := K + H) (by rw [transpose_add,h,g,neg_add]) x := by
  induction x using grass_induction with
  | one => simp [wick_one]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul z x hx => rw [map_smul,map_smul,hx,map_smul]
  | mul x i hx =>
    rw [wick_step,map_add,wick_step,← contraction_wick,hx,wick_step]
    simp only [contraction_sum,Matrix.add_apply,add_smul,sum_add_distrib,add_assoc]

lemma wick_inverse (x : Grass n) :
    wick (K := -K) (by rw [transpose_neg,h]) (wick h x) = x := by
  induction x using grass_induction with
  | one => simp [wick_one]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | smul z x hx => rw [map_smul,map_smul,hx]
  | mul x i hx =>
    rw [wick_step,map_add,wick_step,← contraction_wick,hx]
    simp only [contraction_sum,Matrix.neg_apply,neg_smul,sum_neg_distrib,neg_add_cancel_right]

end Paper.CutComparison
end
