import TargetThinRank.Rescale

/-! Scale all three raw estimates and the signed scalar together. The denominator stays fixed. -/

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

theorem scaled_control (e : actual X c β m n (row T x) T.spectator A K' d)
    {t : ℂ} (b : ‖t‖ ≤ M) :
    actual X c β m n (row T (t • x)) T.spectator (M*A) K' d := by
  obtain ⟨s,R,G,r,g,f,z,h₁,h₂,h₃⟩ := e
  refine ⟨t*s,t • R,t • G,constant_multiple t r,constant_multiple t g,?_,?_,?_,?_,?_⟩
  · rw [scaled_pack,f,smul_sub,smul_sub,mul_smul]
  · rw [scale_raw,z,mul_zero]
  · rw [smul_mul_assoc,scale_raw,norm_mul]
    exact (mul_le_mul b h₁ (norm_nonneg _) ((norm_nonneg t).trans b)).trans_eq (by ring)
  · rw [smul_mul_assoc,scale_raw,norm_mul]
    exact (mul_le_mul b h₂ (norm_nonneg _) ((norm_nonneg t).trans b)).trans_eq (by ring)
  · rw [scale_raw,norm_mul]
    exact (mul_le_mul b h₃ (norm_nonneg _) ((norm_nonneg t).trans b)).trans_eq (by ring)

theorem zero_control (pos : 0 < p m) (a : 0 ≤ A) :
    actual X c β m n (row T 0) T.spectator A K' d := by
  have g : Tame (0 : Observable (N m n)) := tame_const _
  have z : @latticeIntegral (N m n) (β m n) c 0 = 0 := by
    simpa using scale_raw c (β m n) 0 (0 : Observable (N m n))
  have r := scaled_pack (X := X) (m := m) (n := n) T (0 : E) 0
  simp only [zero_smul] at r
  refine ⟨0,0,0,g,g,?_,z,?_,?_,?_⟩
  · simp [r]
  all_goals simp only [zero_mul,z,norm_zero]; positivity

end
end TargetThinRank

#print axioms TargetThinRank.scaled_control
#print axioms TargetThinRank.zero_control
