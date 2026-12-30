import PairObserver.Conditional

/-! Both orientations pay the very same deletion price, even for a nonnormal compressed Gram matrix. -/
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

theorem mirror_reverse (r : K + Kᴴ = (2 * (m:ℂ)) • (K * Kᴴ)) :
    Kᴴ + Kᴴᴴ = (2 * (m:ℂ)) • (Kᴴ * Kᴴᴴ) := by
  let X := (m:ℂ) • K
  have a := mass_circle r
  have e : (1 - (2:ℂ) • X) * (1 - (2:ℂ) • X)ᴴ = 1 := by
    change X + Xᴴ = (2:ℂ) • (X * Xᴴ) at a
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, star_ofNat,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, ← a]
    module
  have f := mul_eq_one_comm.mp e
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, star_ofNat,Matrix.sub_mul,
    Matrix.one_mul,Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul] at f
  rw [conjTranspose_conjTranspose]
  by_cases hm : m = 0
  · simpa only [hm,Complex.ofReal_zero,mul_zero,zero_smul,add_comm] using r
  have g : (2:ℂ) • (Xᴴ + X) = (2:ℂ) • ((2:ℂ) • (Xᴴ * X)) := by
    linear_combination (norm := module) (-1:ℂ) • f
  apply smul_right_injective (Matrix ι ι ℂ) (show (m:ℂ) ≠ 0 by exact_mod_cast hm)
  have w := smul_right_injective (Matrix ι ι ℂ) (show (2:ℂ) ≠ 0 by norm_num) g
  dsimp only [X] at w
  dsimp only
  rw [conjTranspose_smul, show star (m:ℂ) = m by simp,
    Matrix.smul_mul,Matrix.mul_smul] at w
  rw [smul_add, w]
  module

omit [DecidableEq ι] [Fintype α] [DecidableEq α] in
theorem adjoint_gram :
    gram Kᴴ U = (gram K U)ᴴ := by
  simp only [gram,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

omit [DecidableEq α] in
theorem adjoint_block :
    conditioned Kᴴ U Jᴴ = (conditioned K U J)ᴴ := by
  simp only [condition_formula,conjTranspose_sub,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem adjoint_inverse (g : gram K U * J = 1) :
    Jᴴ * gram Kᴴ U = 1 := by
  rw [adjoint_gram,← conjTranspose_mul,g,conjTranspose_one]

theorem adjoint_price (hm : 0 < m)
    (r : K + Kᴴ = (2 * (m:ℂ)) • (K * Kᴴ))
    (g : J * gram K U = 1) (g' : gram K U * J = 1) :
    factor Kᴴ U Jᴴ = factor K U J := by
  have a := real_size _ _ (inverse_mirror g r)
  have b := real_size _ _ (inverse_mirror (adjoint_inverse g') (mirror_reverse r))
  rw [trace_conjTranspose,Complex.star_def,Complex.conj_re] at b
  have e := mul_left_cancel₀ hm.ne' (b.symm.trans a)
  rw [factor,e,factor]

theorem adjoint_var :
    variation E Kᴴ x y = variation E K y x := by
  rw [variation,variation,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [entry,entry,← pull, norm_inner_symm]

theorem charged_right (h : ∀ i, E.P i * K = K * E.P i)
    (hm : 0 < m) (r : K + Kᴴ = (2 * (m:ℂ)) • (K * Kᴴ))
    (g : J * gram K U = 1) (g' : gram K U * J = 1) :
    variation E (conditioned K U J) x y ≤
      ‖x‖ * ‖act K y‖ * factor K U J := by
  have v := charged_var (U:=U) (J:=Jᴴ) E y x (commute_adjoint E K h)
  rwa [adjoint_block,adjoint_var,conjTranspose_conjTranspose,adjoint_price hm r g g',
    mul_comm ‖act K y‖] at v

#print axioms PairObserver.mirror_reverse
#print axioms PairObserver.adjoint_gram
#print axioms PairObserver.adjoint_block
#print axioms PairObserver.adjoint_inverse
#print axioms PairObserver.adjoint_price
#print axioms PairObserver.adjoint_var
#print axioms PairObserver.charged_right

end PairObserver
end
