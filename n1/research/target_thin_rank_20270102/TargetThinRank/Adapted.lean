import TargetThinRank.Local
import TargetThinRank.Orthogonal

/-! An adapted sample at each cutoff controls every unit vector. There is no sampling of the spectator index. -/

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

variable {T : I → Experiment X.R E} {ν : ℕ} {U : ℕ × ℕ → Fin ν → E}
    {Y : ℕ × ℕ → Submodule ℂ E} {D : ℝ}

variable [FiniteDimensional ℂ E]

theorem fit_from_columns (hc : IsCutoff c) (hp : ∀ m, 0 < p m) (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (a : StrictMono φ)
    (d : 0 ≤ D) (span : ∀ᶠ k in stages, samples (Y k) (U k) D)
    (h : localEstimates X c β φ ψ T U) :
    fits stages (measurements X c β φ ψ T) Y := by
  intro s δ t
  have e : 0 < δ / (1 + ν * D) := by positivity
  have r : ∀ᶠ k in stages, ∀ i ∈ s, ∀ j,
      ‖measurements X c β φ ψ T k i (U k j)‖ ≤ δ / (1 + ν * D) :=
    (eventually_all_finset s).mpr fun i _ => local_small hc hp hN a h i e
  have b : ν * D * (δ / (1 + ν * D)) ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [t]
  filter_upwards [r,span] with k u q x hx i hi
  exact (finite_test q (u i hi) x hx).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))

theorem sample_lower (hc : IsCutoff c) (hp : ∀ m, 0 < p m) (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (a : StrictMono φ)
    (hS : X.CutoffLimit c β φ S)
    (hW : PeriodLimit ψ S W₀) (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    (d : 0 ≤ D) (span : ∀ᶠ k in stages, samples (Y k) (U k) D)
    (h : localEstimates X c β φ ψ T U)
    (dim : ∀ᶠ k in stages, ν ≤ Module.finrank ℂ (Y k)) :
    ν ≤ Module.finrank ℂ (nullSpace W₀ T) := by
  apply (rank_iff hS hW grow T ν).mpr
  intro s δ u
  have z := dim.and (fit_from_columns hc hp hN a d span h s δ u)
  rw [stages,eventually_curry_iff] at z
  exact z.frequently.mono fun _ p => p.frequently.mono fun _ r => ⟨_,r⟩

end
end TargetThinRank

#print axioms TargetThinRank.fit_from_columns
#print axioms TargetThinRank.sample_lower
