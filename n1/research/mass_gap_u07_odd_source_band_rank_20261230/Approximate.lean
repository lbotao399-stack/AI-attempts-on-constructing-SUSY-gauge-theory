import ParityRank.Tail
import ParityRank.Small

/-! Bound approximate rank even for a trace-norm perturbation of the original band. -/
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

def approximable (A : Matrix α α ℂ) (r : ℕ) (e : ℝ) : Prop :=
  ∃ W : Matrix α α ℂ, W.rank ≤ r ∧
    ∀ P : Matrix α α ℂ, ‖P‖ ≤ 1 → ‖trace (P * (A-W))‖ ≤ e

omit [DecidableEq ι] in
theorem exact_band (hr : E.rank ≤ r) (F G : Matrix α ι ℂ) (K : Matrix ι ι ℂ)
    {e : ℝ} (he : 0 ≤ e) :
    approximable (F*E*K*Gᴴ) r e := by
  refine ⟨F*E*K*Gᴴ,?_,fun P _ => ?_⟩
  · exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_right _ _).trans hr))
  · simpa using he

theorem Cut.price (C : Cut F G K L E H X u)
    (hK : (K-T).rank ≤ h) (hZ : size (F*T*Gᴴ) ≤ b)
    (hjm : u ≤ j*m) (hb : m^2 * (size (F*T) * size (G*T)) ≤ b)
    (hr : approximable (F*E*K*Gᴴ) r (‖μ‖/2))
    {δ : ℝ} (hd : ∀ P : Matrix α α ℂ, ‖P‖ ≤ 1 → ‖trace (P*(F*H*K*Gᴴ))‖ ≤ δ) :
    ‖μ‖^2/16 ≤ ‖trace (F*T*Gᴴ)-μ‖^2 + (((2*h+r : ℕ) : ℝ)+j^2)*b + ‖μ‖*δ := by
  obtain ⟨W,hw,he⟩ := hr
  obtain ⟨P,hs,hid,hp,hpw,hf,hg,hsize⟩ := common_projection F G K T W
  apply modulus_bound (C.split_signal hf W hpw) (he P hp) (hd P hp)
  rw [add_mul]
  refine add_le_add ?_ (C.low_trace hs hid hp hf hg hjm hb)
  refine (trace_rank_part _ _).trans (mul_le_mul ?_ hZ (size_nonneg _) (by positivity))
  exact hsize.trans (Nat.cast_le.mpr (Nat.add_le_add (Nat.mul_le_mul_left 2 hK) hw))

#print axioms ParityRank.approximable
#print axioms ParityRank.exact_band
#print axioms ParityRank.Cut.price

end ParityRank
end
