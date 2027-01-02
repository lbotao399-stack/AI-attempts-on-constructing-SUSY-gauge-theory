import MeshChiral
import StrengthWilson

/-! # A common two-strength estimate on the sharp and smooth trajectories -/
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice MeasureTheory Filter ConnectedCutoff Reflection
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
noncomputable section

variable {N : Side}

theorem sharp_strength_bound (clip : RG.Clip) (β t : ℝ)
    (hs : t ≤ 1/2000)
    (h : ∀ᵐ U ∂sharpLaw N clip β t, Regular (fermionLinks U) ∧
      ∃ j : ℤ, latticeIndex (opposite N) (fermionLinks U) = 4*j)
    (x y : Site N) (hd : x ≠ y) (ρ σ α τ υ γ : Fin 4) :
    4 * ‖expectation 0 (actionCutoff t β (flowAction clip)) (fun U =>
      latticeField x U (.strength ρ σ α) * latticeField y U (.strength τ υ γ))‖^2 ≤
    ‖expectation 0 (actionCutoff t β (flowAction clip)) (fun U =>
      latticeField x U (.bilinear (decide (α.val < 2))) *
        latticeField y U (.bilinear (decide (γ.val < 2))))‖ := by
  have hr := h.mono fun U hu => hu.1
  rw [sharpLaw_expectation clip β t hs,sharpLaw_expectation clip β t hs,
    ← base_vacuum (opposite N) hr]
  apply ChiralBound.ratio
  apply ChiralBound.integral _ (amplitude_integrable _ hr (tame_const 1))
    (amplitude_integrable _ hr ((latticeField_tame _ _).mul (latticeField_tame _ _)))
    (amplitude_integrable _ hr ((latticeField_tame _ _).mul (latticeField_tame _ _)))
  filter_upwards [h] with U hu
  obtain ⟨hu,j,hj⟩ := hu
  exact strength_chiral_bound _ U hu hj x y hd ρ σ α τ υ γ

/-- The same pointwise estimate holds on both starts for all sufficiently
deep meshes. In particular it holds at the two different fitted couplings. -/
theorem mesh_strength_bound (L : Side) (hL : 1 < L.val) :
    ∃ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ (m B : Side)
      (x y : Site (cell m B L k)), x ≠ y → ∀ (ρ σ α τ υ γ : Fin 4),
      let F := fun U => latticeField x U (.strength ρ σ α) * latticeField y U (.strength τ υ γ)
      let G := fun U => latticeField x U (.bilinear (decide (α.val < 2))) *
        latticeField y U (.bilinear (decide (γ.val < 2)))
      (∀ (u β : ℝ), 0 ≤ u → ∀ clip : RG.Clip,
        let c := actionCutoff (Pressure.temp (u+k*(SU.group.slopeConstant * Real.log L.val)))
          β (flowAction clip)
        4 * ‖expectation 0 c F‖^2 ≤ ‖expectation 0 c G‖) ∧
      (∀ (β : ℝ) {w : SU2 → ℝ}, IsCutoff w → (∀ g, w g ≠ 0 → size g ≤ ε) →
        4 * ‖expectation β w F‖^2 ≤ ‖expectation β w G‖) := by
  obtain ⟨ε,he,he',h⟩ := mesh_index_laws L hL
  refine ⟨ε,he,?_⟩
  filter_upwards [h,mesh_threshold_small L hL he] with k hk ht m B x y hd ρ σ α τ υ γ
  obtain ⟨h₁,h₂⟩ := hk m B (opposite _)
  exact ⟨fun u β hu clip => sharp_strength_bound clip β _
      ((ht u hu).2.trans he') (h₁ u β hu clip) x y hd ρ σ α τ υ γ,
    fun β _ hw hs => strength_expectation_bound β hw
      ((h₂ β hw hs).mono fun _ hU => hU.2) x y hd ρ σ α τ υ γ⟩
end
end Paper.Occupied
