import TargetThinRank.Homogeneous

/-! Reconstitute the full normalization on a ball in the current effective plane, including the zero vector. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}

variable {T : Experiment X.R E} {A K' d M : ℝ} {x : E}

theorem on_ball (p₀ : 0 < p m) (a : 0 ≤ A) {Y : Submodule ℂ E}
    (h : ∀ y ∈ Y, ‖y‖ = 1 → actual X c β m n (row T y) T.spectator A K' d)
    (hx : x ∈ Y) (b : ‖x‖ ≤ M) :
    actual X c β m n (row T x) T.spectator (M*A) K' d := by
  by_cases e : x = 0
  · rw [e]
    exact zero_control p₀ (mul_nonneg ((norm_nonneg x).trans b) a)
  have t := h _ (Y.smul_mem (‖x‖⁻¹ : ℂ) hx) (norm_smul_inv_norm e)
  have u : ‖(‖x‖ : ℂ)‖ ≤ M := by simpa using b
  have v := scaled_control t u
  rwa [smul_inv_smul₀ (by exact_mod_cast norm_ne_zero_iff.mpr e : (‖x‖ : ℂ) ≠ 0)] at v

end
end TargetThinRank

#print axioms TargetThinRank.on_ball
