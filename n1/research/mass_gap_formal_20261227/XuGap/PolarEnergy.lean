import XuGap.WilsonNorm

/-!
# A coercive comparison from the polar decomposition

For A = V B with unitary V and positive B, test B on v + V* v.
The two diagonal terms are bounded below by the floor of B, and
the two cross terms add to twice the Wilson form. No commutation
of B and V or eigenvector choice for the overlap is used.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
namespace XuGap

variable {S : Type*} [Fintype S] [DecidableEq S]

local notation "opS" => (toEuclideanCLM (𝕜 := ℂ) (n := S))

theorem realForm_push (v : SpinSpace S) (U B : CBlock S) :
    realForm v (U * B * star U) = realForm (opS (star U) v) B := by
  rw [mul_assoc, realForm, realForm, map_mul, map_mul, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply]
  have he := realForm_star_right v (opS B (opS (star U) v)) (star U)
  rwa [star_star] at he

theorem polar_form_expand (v : SpinSpace S) (U B : CBlock S) (hb : IsSelfAdjoint B) :
    realForm (opS (1 + star U) v) B =
      realForm v B + realForm (opS (star U) v) B + 2 * realForm v (U * B) := by
  have he : (1 + U) * B * star (1 + U) = B + U * B * star U + U * B + star (U * B) := by
    rw [star_add, star_one, Matrix.star_mul, hb.star_eq, add_mul, one_mul, mul_add, mul_one, add_mul]
    abel
  have hf := realForm_push v (1+U) B
  rw [he, star_add, star_one] at hf
  rw [← hf, realForm_add, realForm_add, realForm_add, realForm_star, realForm_push, two_mul]
  abel

theorem unitary_adjoint_sum (v : SpinSpace S) {U : CBlock S} (h : U ∈ unitary _) :
    ‖opS (1 + star U) v‖ ^ 2 = 4 * ‖opS ((1/2 : ℝ) • (1 + U)) v‖ ^ 2 := by
  rw [← spin_unitary_isometry h, ← ContinuousLinearMap.mul_apply, ← map_mul,
    mul_add, mul_one, unitary.mul_star_self_of_mem h, add_comm U,
    ← Complex.coe_smul (1/2 : ℝ), map_smul, ContinuousLinearMap.smul_apply, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

theorem unitary_star_mem_block {U : CBlock S} (h : U ∈ unitary _) :
    star U ∈ unitary _ := by
  rw [unitary.mem_iff, star_star]
  exact ⟨unitary.mul_star_self_of_mem h, unitary.star_mul_self_of_mem h⟩

variable (F : SpinTransport S)

theorem SpinTransport.wilson_grad_pair (v : SpinSpace S) :
    ‖opS (1-F.step 0) v‖ ^ 2 + ‖opS (1-F.step 1) v‖ ^ 2 ≤
      2 * (‖v‖ ^ 2 + realForm v F.negativeWilson) := by
  have hn : realForm v (-1) = -(‖v‖^2) := by
    rw [realForm, map_neg, map_one, ContinuousLinearMap.neg_apply, ContinuousLinearMap.one_apply,
      inner_neg_right, Complex.neg_re]
    exact congrArg Neg.neg (inner_self_eq_norm_sq (𝕜 := ℂ) v)
  simp only [SpinTransport.negativeWilson, Fin.sum_univ_four, realForm_add, hn,
    F.real_direction, F.real_second]
  linarith only [sq_nonneg ‖opS (1 - F.step 2) v‖, sq_nonneg ‖opS (1 - F.step 3) v‖]

theorem SpinTransport.flat_grad_pair [Nonempty S] (v : SpinSpace S)
    (h : ∀ {r : ℝ}, r ∈ spectrum ℝ F.kernel → 1 ≤ r ^ 2) :
    ‖opS (1-F.step 0) v‖ ^ 2 + ‖opS (1-F.step 1) v‖ ^ 2 ≤
      28 * ‖opS F.halfOverlap v‖ ^ 2 := by
  have hg : ∀ {r : ℝ}, r ∈ spectrum ℝ F.kernel → 1 / 2 ≤ r ^ 2 :=
    fun {_} hr => (by norm_num : (1 : ℝ) / 2 ≤ 1).trans (h hr)
  have hu := F.polar_unitary hg
  have hl := absolute_realForm_lower F.kernel_star h v
  have hr := absolute_realForm_lower F.kernel_star h (opS (star F.polarStep) v)
  rw [spin_unitary_isometry (unitary_star_mem_block hu)] at hr
  have hk := realForm_upper (opS (1 + star F.polarStep) v) _ (F.modulus_norm hg)
  rw [polar_form_expand v _ _ IsSelfAdjoint.cfc, unitary_adjoint_sum v hu,
    ← F.polar_factor hg] at hk
  apply (F.wilson_grad_pair v).trans
  unfold SpinTransport.halfOverlap
  linarith only [hl,hr,hk]

end XuGap

#print axioms XuGap.realForm_push
#print axioms XuGap.polar_form_expand
#print axioms XuGap.unitary_adjoint_sum
#print axioms XuGap.unitary_star_mem_block
#print axioms XuGap.SpinTransport.wilson_grad_pair
#print axioms XuGap.SpinTransport.flat_grad_pair
