import TargetThinRank.Sample
import TargetThinRank.Residual
import TargetThinNull.Selection

/-! For each fixed spectator the constants are allowed to depend on the period. -/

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

def localEstimates (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (φ ψ : ℕ → ℕ) (T : I → Experiment X.R E) (U : ℕ × ℕ → Fin ν → E) : Prop :=
  ∀ i, ∀ᶠ u in atTop, ∃ C K d : ℝ, 0 ≤ C ∧ 0 < d ∧ ∀ᶠ v in atTop, ∀ j,
    estimates X c β (ψ u) (φ v) (row (T i) (U (u,v) j)) (T i).spectator C K d

variable [FiniteDimensional ℂ E]

theorem local_small (hc : IsCutoff c) (hp : ∀ m, 0 < p m) (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (a : StrictMono φ)
    (h : localEstimates X c β φ ψ T U) (i : I) {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ k in stages, ∀ j, ‖measurements X c β φ ψ T k i (U k j)‖ ≤ δ := by
  rw [stages,eventually_curry_iff]
  filter_upwards [h i] with u t
  obtain ⟨C,K,b,c₀,hb,f⟩ := t
  have z := (cost_zero C K hb).comp (inverse_spacing (hN (ψ u)) a (hp (ψ u)))
  filter_upwards [f,z.eventually (gt_mem_nhds d)] with v e small j
  obtain ⟨s,r⟩ := combine (e j) c₀ (hp _) (le_of_lt small)
  rw [measurements,scaled_norm]
  exact (div_le_iff₀ (by positivity)).mpr (TargetThinNull.residual hc r)

end
end TargetThinRank

#print axioms TargetThinRank.localEstimates
#print axioms TargetThinRank.local_small
