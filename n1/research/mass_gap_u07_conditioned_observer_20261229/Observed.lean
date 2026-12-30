import PairObserver.Above

/-! An arbitrary bounded reconstruction from low observed rows. Its range need not respect native heights. -/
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

def reading (H : Matrix ι ι ℂ) (Z : Matrix ι γ ℂ) (W : Matrix γ ι ℂ) :=
  Z * W * (1-H)

def residual (H : Matrix ι ι ℂ) (Z : Matrix ι γ ℂ) (W : Matrix γ ι ℂ) :=
  (1-H) - reading H Z W

omit [DecidableEq γ] in
theorem view_split {L : Matrix ι ι ℂ} :
    reading H Z W * L * B = Z * (W * L) * B - Z * (W * (H * L)) * B := by
  rw [reading,Matrix.mul_sub,Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

theorem view_piece {L : Matrix γ ι ℂ} (h : ‖B‖ ≤ 1) :
    variation E (Z * L * B) x y ≤ ‖x‖ * ‖y‖ * (‖Z‖ * hs L) := by
  refine (var_hs _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact ((hs_right B _).trans (mul_le_of_le_one_right (hs_nonneg _) h)).trans (hs_left _ _)

theorem low_var (h : ‖B‖ ≤ 1) (a : ‖H*K‖ ≤ u) (c : ‖H*K*Uᴴ‖ ≤ V) :
    variation E (reading H Z W * conditioned K U J * B) x y ≤
      ‖x‖ * ‖y‖ * (‖Z‖ * (hs (W * conditioned K U J) + hs W * priceHigh K U J u V)) := by
  rw [view_split,mul_add ‖Z‖,mul_add]
  refine (var_sub _ _ _ _ _).trans (add_le_add (view_piece _ _ _ h) ?_)
  refine (view_piece _ _ _ h).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (by positivity))
  exact (hs_right _ _).trans (mul_le_mul_of_nonneg_left (high_op a c) (hs_nonneg _))

#print axioms PairObserver.reading
#print axioms PairObserver.residual
#print axioms PairObserver.view_split
#print axioms PairObserver.view_piece
#print axioms PairObserver.low_var

end PairObserver
end
