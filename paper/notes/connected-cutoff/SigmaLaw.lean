import SigmaParity
import StripFlow

/-! # The discrete axial identity on the Wilson interpolation -/
namespace Paper.Reflection
open Occupied MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section

theorem strip_index :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ ε > (0:ℝ), ∀ (M : ℕ+) (β : ℝ)
      {w : SU2 → ℝ} (hw : IsCutoff w), (∀ g, w g ≠ 0 → ‖g.val - 1‖ ≤ ε) →
      ∀ (t : ℝ) (cut : Lattice (M*2*B)),
      ∀ᵐ U ∂stripPath (weightLaw (wilsonFamily (M*2*B) β hw)) t,
        Regular (fermionLinks U) ∧ ∃ k : ℤ, latticeIndex cut (fermionLinks U) = 4*k := by
  obtain ⟨B₀,H⟩ := index_multiple
  refine ⟨B₀,fun B hB => ?_⟩
  obtain ⟨ε,he,h⟩ := H B hB
  refine ⟨ε,he,fun M β w hw small t cut => (stripPath_ae _ _ _).mpr ?_⟩
  rw [weightLaw,ae_withDensity_iff (wilsonFamily (M*2*B) β hw).continuous.measurable.ennreal_ofReal]
  refine ae_of_all _ fun U hu => h M cut U ?_
  have d : wilsonWeight β w U ≠ 0 := fun he => hu (by
    change ENNReal.ofReal (wilsonWeight β w U) = 0
    rw [he,ENNReal.ofReal_zero])
  have k : ∀ y (a b : Fin 4), a<b → size (plaquette U y a b) ≤ ε := fun y a b ab => by
    have h' := (Finset.prod_ne_zero_iff.mp d) (y,a,b) (Finset.mem_univ _)
    rw [if_pos ab] at h'
    exact small _ (right_ne_zero_of_mul h')
  intro y i j ij
  rcases lt_or_gt_of_ne ij with r | r
  · exact k y i j r
  · rw [plaquette_flip]; exact (size_inv _).le.trans (k y j i r)

theorem strip_mass_odd :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ ε > (0:ℝ), ∀ (M : ℕ+) (β : ℝ)
      {w : SU2 → ℝ} (hw : IsCutoff w), (∀ g, w g ≠ 0 → ‖g.val - 1‖ ≤ ε) →
      ∀ (t : ℝ) (cut : Lattice (M*2*B)) (j : ℕ), Odd j →
      (massVacuum cut (stripPath (weightLaw (wilsonFamily (M*2*B) β hw)) t)).coeff j = 0 := by
  obtain ⟨B₀,H⟩ := strip_index
  refine ⟨B₀,fun B hB => ?_⟩
  obtain ⟨ε,he,h⟩ := H B hB
  exact ⟨ε,he,fun M β _ hw small t cut _ hj =>
    massVacuum_odd cut (h M β hw small t cut) hj⟩

end
end Paper.Reflection
