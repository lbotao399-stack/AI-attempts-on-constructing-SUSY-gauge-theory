import PairObserver.Joint
import PairObserver.Prices

/-! One deletion pays a second moment of the complete joint displacement, down to the mass scale. -/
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
variable {H B : Matrix ι ι ℂ} {W : Matrix γ ι ℂ} {Z : Matrix ι γ ℂ}
  {u V : ℝ}
variable {L μ : Type} [DecidableEq L] [Fintype L] [Fintype μ]
  {p : Finset L → ℝ} {R : ℝ}
  {w : Finset L → μ → ℝ} (C : Catalog K p m R)
variable {f : σ → ℝ} (A : Cut E K (diagonal E f) u)

include A

theorem joint_cost (B : RowBound K (diagonal E f) U V)
    (hm : 0 < m) (r : K + Kᴴ = (2 * (m:ℂ)) • (K * Kᴴ))
    (g : J * gram K U = 1) (g' : gram K U * J = 1) :
    weightedVariation E (conditioned K U J) x y f ≤
      2 * (‖x‖ * ‖y‖) * priceHigh K U J u V := by
  have a := bare_above (J:=J) E x y A.diag A.native A.upper B.upper
  have b := bare_above (J:=Jᴴ) E y x A.diag (commute_adjoint E K A.native)
    A.reverse B.reverse
  have w : diagonal E f * conditioned Kᴴ U Jᴴ =
      (conditioned K U J * diagonal E f)ᴴ := by
    rw [adjoint_block,conjTranspose_mul,diagonal_real]
  rw [w,adjoint_var,priceHigh,hs_response hm r g g',mul_comm ‖y‖] at b
  refine ((joint_le _ _ _ _ _).trans (add_le_add a b)).trans_eq ?_
  unfold priceHigh
  ring

omit [Fintype L] in
theorem Catalog.joint_each (hf : ∀ i, 0 ≤ f i) (I : Finset L)
    (B : 0 < p I → RowBound K (diagonal E f) (C.U I) V) :
    p I * m * weightedVariation E (C.cell I) x y f ^ 2 ≤
      8 * (‖x‖*‖y‖)^2 *
        (u^2 * (p I*m) + 2*V^2*(∑ i ∈ I, p (I.erase i))) := by
  rcases (C.pos I).eq_or_lt with t|t
  · rw [← t,zero_mul,zero_mul]
    have i := sum_nonneg (s:=I) fun i _ => C.pos (I.erase i)
    positivity
  obtain ⟨a⟩ := C.old I t
  let e := hs (response K (C.U I) (C.J I))
  have b : p I * m * e^2 = 2 * (∑ i ∈ I, p (I.erase i)) := by
    rw [sum_subtype I (p := fun i => i ∈ I) (fun _ => Iff.rfl)
      (fun i => p (I.erase i)), ← delete_price t _ a C.mirror]
    rw [show e^2 = _ from hs_sq _]
  have c := joint_cost E x y A (B t) C.mass C.mirror a.left a.right
  have j : priceHigh K (C.U I) (C.J I) u V ^ 2 ≤ 2 * (u^2 + V^2 * e^2) := by
    change (u+V*e)^2 ≤ 2 * (u^2 + V^2 * e^2)
    linarith only [sq_nonneg (u-V*e)]
  have q := pow_le_pow_left₀ (joint_nonneg E _ x y _ hf) c 2
  rw [mul_pow (2 * _)] at q
  refine (mul_le_mul_of_nonneg_left
    (q.trans (mul_le_mul_of_nonneg_left j (sq_nonneg _))) (mul_pos t C.mass).le).trans_eq ?_
  linear_combination (8 * (‖x‖*‖y‖)^2 * V^2) * b

#print axioms PairObserver.joint_cost
#print axioms PairObserver.Catalog.joint_each

end PairObserver
end
