import OrbitDual
import OrbitSeparable
import CommonSubsequence

/-! # One cutoff subsequence for all retained Fock operators -/
set_option synthInstance.maxSize 24000
set_option maxRecDepth 6000
set_option maxHeartbeats 800000
namespace Paper.Occupied
open YM YM.Lattice YM.CF YM.CF.Fock YM.CF.Tulip YM.CF.Spire YM.CF.Skye YM.CF.Scree
open MeasureTheory TopologicalSpace Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
attribute [local instance] opCStarAlgebra

abbrev integrableOperators (s : Side) := Orbit s →₁[city s] FC (Single s)

/-- The bound may start at a different cutoff for every fixed period and level. -/
theorem orbit_operator_subsequence {ι : Type} [Countable ι] (n : ι → Side)
    (v : ∀ j, ℕ → OrbitVector (n j)) (b : ι → ℝ)
    (hb : ∀ j, ∀ᶠ k in atTop, AEStronglyMeasurable (v j k) (city _) ∧
      ∀ᵐ u ∂city _, ‖(orbitValue (v j k))⁻¹ • v j k u‖ ≤ b j) :
    ∃ ψ : ∀ j, integrableOperators (n j) →L[ℂ] ℂ,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, ‖ψ j‖ ≤ b j ∧
        ∀ (F : Orbit (n j) → FC (Single (n j))) (hF : Integrable F (city _)),
          Tendsto (fun k => retainedRatio (v j (φ k)) F) atTop (𝓝 (ψ j (hF.toL1 F))) := by
  classical
  let E (j : ι) : Type := integrableOperators (n j)
  letI : ∀ j, SeparableSpace (E j) := fun j => orbit_L1_separable (n j)
  let A (j : ι) (k : ℕ) := AEStronglyMeasurable (v j k) (city _) ∧
      ∀ᵐ u ∂city _, ‖(orbitValue (v j k))⁻¹ • v j k u‖ ≤ b j
  let L (j : ι) (k : ℕ) : E j →L[ℂ] ℂ :=
    if h : A j k then retainedFunctional (v j k) h.1 h.2 else 0
  have hl (j : ι) : ∀ᶠ k in atTop, ‖L j k‖ ≤ b j := by
    filter_upwards [hb j] with k hk
    rw [show L j k = retainedFunctional (v j k) hk.1 hk.2 from dif_pos (show A j k from hk)]
    exact retainedFunctional_norm_le _ _ _
  obtain ⟨ψ,φ,hφ,hψ⟩ := common_subseq E L b hl
  refine ⟨ψ,φ,hφ,fun j => ⟨(hψ j).1,fun F hF => ((hψ j).2 (hF.toL1 F)).congr' ?_⟩⟩
  filter_upwards [hφ.tendsto_atTop.eventually (hb j)] with k hk
  dsimp only [L]
  rw [dif_pos (show A j (φ k) from hk)]
  exact retainedFunctional_toL1 _ _ _ hF

end
end Paper.Occupied
