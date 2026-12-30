import ParityRank.Approximate

/-! An alternative first moment payment when each appended pair is already small. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver
open scoped Matrix.L2OpNorm InnerProductSpace
variable {α ι : Type} [Fintype α] [Fintype ι]
open Module
variable [DecidableEq α] [DecidableEq ι]
variable {F G : Matrix α ι ℂ} {K T L E H X : Matrix ι ι ℂ}
  {h r : ℕ} {u j m b : ℝ} {μ : ℂ}

theorem Cut.linear (C : Cut F G K L E H X u)
    (hK : (K-T).rank ≤ h) (hZ : size (F*T*Gᴴ) ≤ b)
    (hr : approximable (F*E*K*Gᴴ) r (‖μ‖/2))
    {δ : ℝ} (hd : ∀ P : Matrix α α ℂ, ‖P‖ ≤ 1 → ‖trace (P*(F*H*K*Gᴴ))‖ ≤ δ) :
    ‖μ‖^2/16 ≤ ‖trace (F*T*Gᴴ)-μ‖^2 + ((2*h+r : ℕ) : ℝ)*b +
      ‖μ‖*(δ + (u/2)*(size (F*T) + size (G*T))) := by
  obtain ⟨W,hw,he⟩ := hr
  obtain ⟨P,hs,hid,hp,hpw,hf,hg,hsize⟩ := common_projection F G K T W
  let p := trace ((1-P)*(F*T*Gᴴ))
  let l := trace (P*(F*L*K*Gᴴ))
  let w := trace (P*(F*E*K*Gᴴ-W))
  let a := trace (P*(F*H*K*Gᴴ))
  have hz : trace (F*T*Gᴴ) = p + 0 + w + (a+l) := by
    rw [C.split_signal hf W hpw]
    dsimp [p,l,w,a]
    abel
  apply modulus_bound hz (he P hp)
  · refine (norm_add_le _ _).trans (add_le_add (hd P hp) ?_)
    have hu := (norm_nonneg _).trans C.small
    have hx := size_nonneg (F*T)
    have hy := size_nonneg (G*T)
    apply le_of_sq_le_sq _ (by positivity)
    refine (C.low_trace hs hid hp hf hg (j:=u) (m:=1) (b:=size (F*T) * size (G*T))
      (by simp) (by simp)).trans ?_
    have h : 4 * (size (F*T) * size (G*T)) ≤ (size (F*T)+size (G*T))^2 := by
      nlinarith [sq_nonneg (size (F*T)-size (G*T))]
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg u)]
  · rw [norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero]
    refine (trace_rank_part _ _).trans (mul_le_mul ?_ hZ (size_nonneg _) (by positivity))
    exact hsize.trans (Nat.cast_le.mpr (Nat.add_le_add (Nat.mul_le_mul_left 2 hK) hw))

#print axioms ParityRank.Cut.linear

end ParityRank
end
