import TargetThinRank.Unit

/-! For fixed limiting directions the witness can be taken to be the actual one-row reading. No bound on the absolute scalar enters. -/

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

variable [FiniteDimensional ℂ E]

theorem full_plane (hc : IsCutoff c) (hS : X.CutoffLimit c β φ S)
    (hW : PeriodLimit ψ S W₀) (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    (T : I → Experiment X.R E) (s : Finset I) {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ k in stages, hits X c β (ψ k.1) (φ k.2) T s δ (nullSpace W₀ T) := by
  have a : ∀ i, Tendsto (fun k => response (T i) (readout X c β φ ψ k))
      stages (𝓝 (response (T i) W₀)) := fun i => limit_response hS hW grow (T i)
  have f := forward (A := fun k i => response (T i) (readout X c β φ ψ k))
    (F := fun i => response (T i) W₀) a s d
  filter_upwards [f] with k t x hx nx i hi
  have hx' : x ∈ common (fun i => response (T i) W₀) := by
    apply mem_common.mpr
    intro j
    rw [response_apply,connected]
    exact sub_eq_zero.mpr ((reads_zero W₀ T x).mp hx j)
  have b := t x hx' i hi
  rw [response_apply,nx,mul_one] at b
  exact ⟨_,canonical hc d.le b⟩

end
end TargetThinRank

#print axioms TargetThinRank.full_plane
