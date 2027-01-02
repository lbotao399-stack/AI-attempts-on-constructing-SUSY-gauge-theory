import TargetThinNull.Residual

/-! A fixed continuum row may be approached by a new row at each selected pair of cutoffs. Both observations use the identical row. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}

def trial (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (φ ψ : ℕ → ℕ) {l : ℕ} (D : Fin l → SumOf X.R) (b : Fin l → ℂ) (q : Word X.R) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ i in atTop, ∃ᶠ k in atTop,
    ∃ (a : Fin l → ℂ) (s : ℂ), ‖a - b‖ ≤ ε ∧
      scalarTest X c β (ψ i) (φ k) (combination a D) q s ε

theorem as_frequent (hc : IsCutoff c)
    {l : ℕ} {D : Fin l → SumOf X.R} {b : Fin l → ℂ} {q : Word X.R}
    (h : trial X c β φ ψ D b q) {ε : ℝ} (e : 0 < ε) :
    ∃ᶠ k in stages, ∃ a : Fin l → ℂ, ‖a - b‖ ≤ ε ∧
      ‖∑ j, a j * connected (readout X c β φ ψ k) (D j) q‖ ≤
        ε * (1 + ‖readout X c β φ ψ k q‖) := by
  rw [stages,frequently_curry_iff]
  apply (h ε e).mono
  intro i hi
  apply hi.mono
  rintro n ⟨a,s,ha,hn⟩
  refine ⟨a,ha,?_⟩
  rw [← linear]
  exact residual hc hn

end
end TargetThinNull

#print axioms TargetThinNull.trial
#print axioms TargetThinNull.as_frequent
