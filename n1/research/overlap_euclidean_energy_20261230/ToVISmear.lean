import ToVIInput
import ToVIIntegral

/-! Before taking limits, both the scalar integrand and its norm majorant
are expressed solely through the reflection kernel. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace OSInsertion
variable {X W H : Type} [MeasureSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem smear {A : W → H} {K : W → W → ℂ}
    (gram : ∀ a b, ⟪A a,A b⟫_ℂ = K a b) (d : Dense (Submodule.span ℂ (range A) : Set H))
    {b : W} {g : X → ℂ} {u : X → ℕ → W} {F : X → H}
    (s : Smearing K b g u) (l : ∀ᵐ x, g x ≠ 0 → Tendsto (fun j => A (u x j)) atTop (𝓝 (F x)))
    (v : H) : ⟪v,A b⟫_ℂ = ∫ x, g x * ⟪v,F x⟫_ℂ := by
  obtain ⟨⟨G,ig,bound⟩,s⟩ := s
  let Y := fun x => g x • F x
  let Yj := fun j x => g x • A (u x j)
  have lim : ∀ᵐ x, Tendsto (fun j => Yj j x) atTop (𝓝 (Y x)) := by
    filter_upwards [l] with x hx
    by_cases e : g x = 0
    · simp [Y,Yj,e]
    exact tendsto_const_nhds.smul (hx e)
  have bj : ∀ᵐ x, ∀ j, ‖Yj j x‖ ≤ G x := by
    filter_upwards [bound] with x hx
    intro j
    rw [show Yj j x = g x • A (u x j) from rfl,norm_smul,norm_eq_sqrt_re_inner (𝕜 := ℂ)
      (A (u x j)),gram]
    exact hx j
  have by' : ∀ᵐ x, ‖Y x‖ ≤ G x := by
    filter_upwards [bj,lim] with x hx tx
    exact le_of_tendsto' tx.norm hx
  have all (a : W) : Integral Y (A b) (A a) := by
    refine scalar_limit ig bj lim ?_ ?_
    · intro j
      simpa only [Yj,inner_smul_right,gram] using (s a).1 j
    simpa only [Yj,inner_smul_right,gram] using (s a).2
  simpa only [Y,inner_smul_right] using dominated ig by' A d all v

#print axioms OSInsertion.smear
end OSInsertion
