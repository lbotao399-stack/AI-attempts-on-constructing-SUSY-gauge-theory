import ChiralSpin
import ChiralWilson

/-! # The strength and bilinear two-point functions on the same Wilson lattice -/
namespace Paper.Reflection
open MeasureTheory Occupied
open scoped ComplexOrder Matrix.Norms.L2Operator
noncomputable section

section
variable {N : ℕ+} (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (h : ∀ᵐ U ∂weightLaw (wilsonFamily N β hw),
      ∃ k : ℤ, latticeIndex (opposite N) (fermionLinks U) = 4*k)
    (x y : Lattice N) (hd : x ≠ y) (ρ σ α τ υ γ : Fin 4)
include hw h hd

theorem strength_expectation_bound :
    4 * ‖expectation β w (fun U => latticeField x U (.strength ρ σ α) *
      latticeField y U (.strength τ υ γ))‖^2 ≤
    ‖expectation β w (fun U => latticeField x U (.bilinear (decide (α.val < 2))) *
      latticeField y U (.bilinear (decide (γ.val < 2))))‖ := by
  refine chiral_wilson_bound β hw ((latticeField_tame _ _).mul (latticeField_tame _ _))
    ((latticeField_tame _ _).mul (latticeField_tame _ _)) ?_ ?_
  · filter_upwards [weightLaw_regular (wilsonFamily N β hw)] with U hu
    exact double_chiral_nonneg (opposite N) (fermionLinks U) hu U
      (x,decide (α.val < 2)) (y,decide (γ.val < 2)) hd
  · filter_upwards [weightLaw_regular (wilsonFamily N β hw), h] with U hu hk
    obtain ⟨k,hk⟩ := hk
    exact physical_strength_index_bound (opposite N) U hu hk x y ρ σ α τ υ γ hd

theorem strength_expectation_same (he : decide (α.val < 2) = decide (γ.val < 2)) :
    expectation β w (fun U => latticeField x U (.strength ρ σ α) *
      latticeField y U (.strength τ υ γ)) = 0 := by
  rw [weightLaw_expectation β hw,baseMoment,integral_eq_zero_of_ae,zero_div]
  filter_upwards [weightLaw_regular (wilsonFamily N β hw), h] with U hu hk
  obtain ⟨k,hk⟩ := hk
  exact physical_strength_same_zero (opposite N) U hu hk x y ρ σ α τ υ γ hd he

end

theorem strength_wilson :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ ε > (0:ℝ), ∀ (M : ℕ+) (β : ℝ)
      {w : SU2 → ℝ}, IsCutoff w → (∀ g, w g ≠ 0 → ‖g.val - 1‖ ≤ ε) →
      ∀ (x y : Lattice (M*2*B)), x ≠ y → ∀ (ρ σ α τ υ γ : Fin 4),
      4 * ‖expectation β w (fun U => latticeField x U (.strength ρ σ α) *
        latticeField y U (.strength τ υ γ))‖^2 ≤
        ‖expectation β w (fun U => latticeField x U (.bilinear (decide (α.val < 2))) *
          latticeField y U (.bilinear (decide (γ.val < 2))))‖ ∧
      (decide (α.val < 2) = decide (γ.val < 2) →
        expectation β w (fun U => latticeField x U (.strength ρ σ α) *
          latticeField y U (.strength τ υ γ)) = 0) := by
  obtain ⟨B₀,H⟩ := strip_index
  refine ⟨B₀,fun B hB => ?_⟩
  obtain ⟨ε,he,H'⟩ := H B hB
  refine ⟨ε,he,fun M β w hw small x y hd ρ σ α τ υ γ => ?_⟩
  have h := ((stripPath_ae _ _ _).mp (H' M β hw small 0 (opposite (M*2*B)))).mono fun _ hu => hu.2
  exact ⟨strength_expectation_bound β hw h x y hd ρ σ α τ υ γ,
    strength_expectation_same β hw h x y hd ρ σ α τ υ γ⟩

end
end Paper.Reflection
