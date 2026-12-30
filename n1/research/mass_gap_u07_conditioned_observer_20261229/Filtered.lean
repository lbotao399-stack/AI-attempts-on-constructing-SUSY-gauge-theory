import PairObserver.Amplitude

/-! The auxiliary observation can be rough away from the high filtered covariance. -/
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


structure Filtered (K H : Matrix ι ι ℂ) (W : Matrix γ ι ℂ)
    (U : Matrix α ι ℂ) (L₀ M₀ : ℝ) : Prop where
  left : Amplitude K H W U L₀ M₀
  right : Amplitude Kᴴ H W U L₀ M₀

theorem Filtered.via (A : Cut E K H u) (r : RowBound K H U V)
    (s₁ : H*K = K*H) (s₂ : H*Kᴴ = Kᴴ*H)
    (hm : 0 < m) (h : K + Kᴴ = (2 * (m:ℂ)) • (K * Kᴴ))
    (T : Matrix γ ι ℂ) :
    Filtered K H W U (hs T*u + hs ((W-T)*K))
      (‖T‖*V + hs ((W-T)*K)*‖U‖) := by
  refine ⟨original_amplitude s₁ A.high A.upper r.upper T, ?_⟩
  have a := original_amplitude (W:=W) s₂ A.high A.reverse r.reverse T
  rwa [hs_read hm h] at a

theorem filtered_low (h : ‖B‖ ≤ 1) (a : Amplitude K H W U L₀ M₀) :
    variation E (reading H Z W * conditioned K U J * B) x y ≤
      ‖x‖ * ‖y‖ *
      (‖Z‖ * (hs (W * conditioned K U J) + priceHigh K U J L₀ M₀)) := by
  rw [view_split,mul_add ‖Z‖,mul_add]
  refine (var_sub _ _ _ _ _).trans (add_le_add (view_piece _ _ _ h) ?_)
  refine (view_piece _ _ _ h).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (by positivity))
  exact a.split

#print axioms PairObserver.Filtered
#print axioms PairObserver.Filtered.via
#print axioms PairObserver.filtered_low

end PairObserver
end
