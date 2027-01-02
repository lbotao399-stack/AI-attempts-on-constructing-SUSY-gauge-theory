import TargetThinRank.Scale

/-! The spectator divisor uses the same finite lattice reading as the connected row. -/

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

theorem limit_scaled (hS : X.CutoffLimit c β φ S)
    (hW : PeriodLimit ψ S W₀) (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    (T : Experiment X.R E) :
    Tendsto (fun k => scaled (readout X c β φ ψ k) T) stages (𝓝 (scaled W₀ T)) := by
  have t := (selected hS hW grow T.clean).norm.const_add 1
  have a := (Complex.continuous_ofReal.tendsto _).comp t
  have p : 0 < 1 + ‖W₀ T.spectator‖ := by positivity
  have ne : (↑(1+‖W₀ T.spectator‖) : ℂ) ≠ 0 := by exact_mod_cast p.ne'
  exact (a.inv₀ ne).smul (limit_response hS hW grow T)

def nullSpace (W : Word X.R → ℂ) (T : I → Experiment X.R E) : Submodule ℂ E :=
  common fun i => scaled W (T i)

def measurements (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (φ ψ : ℕ → ℕ) (T : I → Experiment X.R E) (k : ℕ × ℕ) (i : I) : E →L[ℂ] ℂ :=
  scaled (readout X c β φ ψ k) (T i)

end
end TargetThinRank

#print axioms TargetThinRank.limit_scaled
#print axioms TargetThinRank.nullSpace
#print axioms TargetThinRank.measurements
