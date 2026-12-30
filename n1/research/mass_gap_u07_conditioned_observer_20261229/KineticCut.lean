import PairObserver.Weights
import PairObserver.Reduction

/-! Every bounded native radial weight below the reference slope gives an admissible cut. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped Matrix.L2OpNorm InnerProductSpace
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
variable (E : Resolution ι σ) {D K : Matrix ι ι ℂ} {u : ℝ} {c f : σ → ℝ}

theorem kinetic_cut
    (d : ∀ x i, ‖act D (act (E.P i) x)‖^2 = c i ^ 2 * ‖act (E.P i) x‖^2)
    (g : ∀ i, E.P i * D = D * E.P i)
    (t : ∀ i, E.P i * K = K * E.P i)
    (n : ‖D*K‖ ≤ 1)
    (hu : 0 ≤ u) (hf : ∀ i, 0 ≤ f i) (hb : ∀ i, f i ≤ 1) (hc : ∀ i, f i ≤ u * c i) :
    Cut E K (diagonal E f) u := by
  have a : ‖diagonal E f * K‖ ≤ u := by
    apply operator_test _ hu
    intro x
    rw [compose]
    refine (spectral_comparison E D _ (d _) g hf hc).trans ?_
    rw [← compose]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) ((acting _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) n)) 2
  have b : ‖diagonal E f * Kᴴ‖ ≤ u := by
    rw [← l2_opNorm_conjTranspose,conjTranspose_mul,diagonal_real,
      conjTranspose_conjTranspose,← multiplier E K t]
    exact a
  refine ⟨diagonal_comm E f,t,diagonal_norm_le E hf hb,?_,a,b⟩
  rw [← complement]
  exact diagonal_norm_le E (fun i => sub_nonneg.mpr (hb i))
    (fun i => sub_le_self _ (hf i))

def clipped (u : ℝ) (c : σ → ℝ) (i : σ) := min 1 (u * c i)

omit [Fintype σ] in
theorem clip_pos (hu : 0 ≤ u) (h : ∀ i, 0 ≤ c i) (i) :
    0 ≤ clipped u c i := le_min zero_le_one (mul_nonneg hu (h i))

theorem clipped_cut
    (d : ∀ x i, ‖act D (act (E.P i) x)‖^2 = c i ^ 2 * ‖act (E.P i) x‖^2)
    (g : ∀ i, E.P i * D = D * E.P i)
    (t : ∀ i, E.P i * K = K * E.P i)
    (n : ‖D*K‖ ≤ 1) (hu : 0 ≤ u) (h : ∀ i, 0 ≤ c i) :
    Cut E K (diagonal E (clipped u c)) u :=
  kinetic_cut E d g t n hu (clip_pos hu h) (fun _ => min_le_left _ _) (fun _ => min_le_right _ _)

#print axioms PairObserver.kinetic_cut
#print axioms PairObserver.clipped
#print axioms PairObserver.clip_pos
#print axioms PairObserver.clipped_cut

end PairObserver
end
