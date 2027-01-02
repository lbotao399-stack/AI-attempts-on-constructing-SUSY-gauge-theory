import TargetThinRank.Joint

/-! The two residuals need only be tested on unit vectors of the candidate plane. Scalar witnesses can vary without a bound. -/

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

def hits (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (m n : ℕ)
    (T : I → Experiment X.R E) (s : Finset I) (δ : ℝ) (Y : Submodule ℂ E) : Prop :=
  ∀ x ∈ Y, ‖x‖ = 1 → ∀ i ∈ s, ∃ z : ℂ,
    scalarTest X c β m n (row (T i) x) (T i).spectator z δ

theorem scale_unit {s : Finset I} {δ : ℝ}
    (t : ∀ x ∈ H, ‖x‖ = 1 → ∀ i ∈ s, ‖F i x‖ ≤ δ) : passes F s δ H := by
  intro x hx i hi
  by_cases e : x = 0
  · simp [e]
  have p := norm_pos_iff.mpr e
  have k := t _ (H.smul_mem (‖x‖⁻¹ : ℂ) hx) (norm_smul_inv_norm e) i hi
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg p.le,
    inv_mul_le_iff₀ p,mul_comm] at k
  exact k

theorem test [FiniteDimensional ℂ E] (hc : IsCutoff c)
    {T : I → Experiment X.R E} {s : Finset I} {δ : ℝ} (h : hits X c β m n T s δ H) :
    passes (fun i => scaled (X.value c β m n) (T i)) s δ H := by
  apply scale_unit
  intro x hx nx i hi
  obtain ⟨z,t⟩ := h x hx nx i hi
  rw [scaled_norm]
  exact (div_le_iff₀ (by positivity)).mpr (TargetThinNull.residual hc t)

end
end TargetThinRank

#print axioms TargetThinRank.hits
#print axioms TargetThinRank.scale_unit
#print axioms TargetThinRank.test
