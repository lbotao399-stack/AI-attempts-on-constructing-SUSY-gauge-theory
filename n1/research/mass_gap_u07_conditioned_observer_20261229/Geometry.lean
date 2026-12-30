import PairObserver.Dual

/-! Hilbert-Schmidt norm with matrices on both sides, and symmetry of the response. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped Matrix.L2OpNorm InnerProductSpace
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
open VacuumRank
variable (E : Resolution ι σ)
  {α : Type} [Fintype α] [DecidableEq α]
  {K : Matrix ι ι ℂ} {U : Matrix α ι ℂ} {J : Matrix α α ℂ}
  (x y : vec ι) {m : ℝ}
variable {γ : Type} [Fintype γ] [DecidableEq γ]

def hs {a b : Type} [Fintype a] [Fintype b] (A : Matrix a b ℂ) := Real.sqrt (size A)

section
variable (B : Matrix α γ ℂ)

omit [DecidableEq α] [DecidableEq γ] in
theorem hs_nonneg : 0 ≤ hs B := Real.sqrt_nonneg _

omit [DecidableEq α] [DecidableEq γ] in
theorem hs_sq : hs B ^ 2 = size B := Real.sq_sqrt (size_nonneg _)

omit [DecidableEq α] [DecidableEq γ] in
theorem hs_adjoint : hs Bᴴ = hs B := by rw [hs,size_adjoint,hs]

omit [DecidableEq α] in
theorem hs_bound : ‖B‖ ≤ hs B := Real.le_sqrt_of_sq_le (op_bound _)

omit [DecidableEq α] in
theorem hs_left (C : Matrix γ ι ℂ) : hs (B*C) ≤ ‖B‖ * hs C := by
  have a := Real.sqrt_le_sqrt (size_product B C)
  rwa [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)] at a

theorem hs_right (C : Matrix ι α ℂ) : hs (C*B) ≤ hs C * ‖B‖ := by
  rw [← hs_adjoint,conjTranspose_mul,mul_comm (hs C)]
  simpa only [hs_adjoint,l2_opNorm_conjTranspose] using hs_left Bᴴ Cᴴ

end

theorem hs_response (hm : 0 < m)
    (r : K + Kᴴ = (2 * (m:ℂ)) • (K * Kᴴ))
    (g : J * gram K U = 1) (g' : gram K U * J = 1) :
    hs (response Kᴴ U Jᴴ) = hs (response K U J) := by
  have a := real_size _ _ (inverse_mirror g r)
  have b := real_size _ _ (inverse_mirror (adjoint_inverse g') (mirror_reverse r))
  rw [trace_conjTranspose,Complex.star_def,Complex.conj_re] at b
  exact congrArg Real.sqrt (mul_left_cancel₀ hm.ne' (b.symm.trans a))

omit [DecidableEq α] in
theorem hs_read (hm : 0 < m)
    (r : K + Kᴴ = (2 * (m:ℂ)) • (K * Kᴴ)) :
    hs (U * Kᴴ) = hs (U * K) := by
  have a := real_size _ _ (apply_mirror K U _ r)
  have b := real_size _ _ (apply_mirror Kᴴ U _ (mirror_reverse r))
  change (trace (gram Kᴴ U)).re = _ at b
  rw [adjoint_gram,trace_conjTranspose,Complex.star_def,Complex.conj_re] at b
  exact congrArg Real.sqrt (mul_left_cancel₀ hm.ne' (b.symm.trans a))

theorem var_add (A B : Matrix ι ι ℂ) :
    variation E (A + B) x y ≤ variation E A x y + variation E B x y := by
  rw [variation,variation,variation,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  unfold entry
  simp only [act,map_add,LinearMap.add_apply,inner_add_right]
  exact norm_add_le _ _

#print axioms PairObserver.hs
#print axioms PairObserver.hs_nonneg
#print axioms PairObserver.hs_sq
#print axioms PairObserver.hs_adjoint
#print axioms PairObserver.hs_bound
#print axioms PairObserver.hs_left
#print axioms PairObserver.hs_right
#print axioms PairObserver.hs_response
#print axioms PairObserver.hs_read
#print axioms PairObserver.var_add

end PairObserver
end
