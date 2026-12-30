import TargetReconstruction.ScalingClause.Limit

/-! # No power of the scale describes the two-point function

`scalingClause`: the second clause of `Paper.Interacting` follows from the Wightman axioms and the logarithm in the Euclidean two-point function at
short distance (`LogarithmicTwoPoint`). -/

namespace TargetReconstruction
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace
noncomputable section

/-- For no real `d` the two-point function, multiplied by `s ^ (-d)`, has a limit at scale `s → 0` that is not zero. -/
theorem scalingClause (T : QuantumTheory) (hW : IsWightman T) (hL : LogarithmicTwoPoint T) (Ω : T.domain) (hΩ : (Ω : T.H) = T.vacuum) :
    ¬ ∃ (d : ℝ) (L : 𝓢(Space,ℂ) → 𝓢(Space,ℂ) → ℂ), (∃ f g, L f g ≠ 0) ∧ ∀ (f g : 𝓢(Space,ℂ)) (f' g' : ℝ → 𝓢(Space,ℂ)),
      (∀ s > 0, ∀ x, f' s (s • x) = f x) → (∀ s > 0, ∀ x, g' s (s • x) = g x) →
        Tendsto (fun s => (s ^ (-d) : ℝ) * T.twoPoint Ω (f' s) (g' s)) (𝓝[>] 0) (𝓝 (L f g)) := by
  rintro ⟨d, Λ, ⟨f₁, g₁, hne⟩, hΛ⟩
  obtain ⟨r, Λ', r0, hr, hne', hΛ'⟩ := hL
  obtain ⟨p, P⟩ := Scaling.exists_profile
  obtain ⟨C, D, hE⟩ := Scaling.exists_pair hW hΩ
  have lim (f g : Test) := hΛ f g (fun s => Scaling.dil s f) (fun s => Scaling.dil s g) (fun s hs => Scaling.dil_smul hs f) fun s hs => Scaling.dil_smul hs g
  obtain ⟨f, g, G, hf, hg, h₀, h₁, hF, hG, G1⟩ := Scaling.exists_symmetric P
  have z := Scaling.log_zero D hE P lim r0 hr hne' (fun f g hs => hΛ' f g (fun n => Scaling.dil (r n) f) (fun n => Scaling.dil (r n) g) hs
    (fun n => Scaling.dil_smul (r0 n) f) fun n => Scaling.dil_smul (r0 n) g) hf hg h₀ h₁ hF hG
  exact hne (Scaling.limit_zero hW hΩ lim G G1 z f₁ g₁)

end
end TargetReconstruction
