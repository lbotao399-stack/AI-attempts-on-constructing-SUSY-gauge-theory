import PairObserver.Filtered
import PairObserver.Payment

/-! The resulting two-sided price uses only the true filtered mixed columns. -/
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
variable {L₀ M₀ : ℝ}

theorem filtered_var (A : Cut E K H u) (B : RowBound K H U V)
    (F : Filtered K H W U L₀ M₀)
    (h : ‖residual H Z W‖ ≤ 1) (hm : 0 < m)
    (r : K + Kᴴ = (2 * (m:ℂ)) • (K * Kᴴ))
    (g : J * gram K U = 1) (g' : gram K U * J = 1) :
    variation E (outside (residual H Z W) (conditioned K U J)) x y ≤
      2 * (‖x‖ * ‖y‖) * (1 * ((u+‖Z‖*L₀) + (V+‖Z‖*M₀) * hs (response K U J)) +
        ‖Z‖ * hs (W * conditioned K U J)) := by
  have l : ‖(1-H)ᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact A.low
  have v : ‖(residual H Z W)ᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  have a := bare_above (J:=J) E x y A.diag A.native A.upper B.upper
  have b := high_var (J:=Jᴴ) E y x
    (diag_product E A.diag (commute_adjoint E K A.native)) (dual_cut E A.diag)
    l A.reverse B.reverse
  have c := filtered_low (J:=J) (Z:=Z) (W:=W) E x y l F.left
  have d := filtered_low (J:=Jᴴ) (Z:=Z) (W:=W) E y x v F.right
  have e : priceHigh Kᴴ U Jᴴ u V = priceHigh K U J u V := by
    rw [priceHigh, hs_response hm r g g',priceHigh]
  rw [adjoint_block,e] at b
  have f : priceHigh Kᴴ U Jᴴ L₀ M₀ = priceHigh K U J L₀ M₀ := by
    rw [priceHigh, hs_response hm r g g',priceHigh]
  rw [adjoint_block,f] at d
  rw [hs_read hm (conditional_mirror _ _ _ g r)] at d
  refine ((price_parts _ _ _ _).trans
    (add_le_add (add_le_add a b) (add_le_add c d))).trans_eq ?_
  unfold priceHigh
  ring

#print axioms PairObserver.filtered_var

end PairObserver
end
