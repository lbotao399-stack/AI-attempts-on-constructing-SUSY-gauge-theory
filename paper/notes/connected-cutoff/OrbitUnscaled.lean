import OrbitOperator

/-! # Simultaneous unnormalized limits at fixed retained levels -/
set_option synthInstance.maxSize 24000
set_option maxRecDepth 6000
set_option maxHeartbeats 800000
namespace Paper.Occupied
open YM YM.Lattice YM.CF YM.CF.Fock YM.CF.Tulip YM.CF.Spire YM.CF.Skye YM.CF.Scree
open MeasureTheory TopologicalSpace Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
attribute [local instance] opCStarAlgebra

/-- No lower bound, sign or even nonvanishing of the partition is needed. -/
theorem compensated_subsequence {ι : Type} [Countable ι] (n : ι → Side)
    (v : ∀ j, ℕ → OrbitVector (n j)) (c : ι → ℕ → ℂ) (b : ι → ℝ)
    (hb : ∀ j, ∀ᶠ k in atTop, AEStronglyMeasurable (v j k) (city _) ∧
      ∀ᵐ u ∂city _, ‖c j k • v j k u‖ ≤ b j) :
    ∃ ψ : ∀ j, integrableOperators (n j) →L[ℂ] ℂ,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, ‖ψ j‖ ≤ b j ∧
        ∀ (F : Orbit (n j) → FC (Single (n j))) (hF : Integrable F (city _)),
          Tendsto (fun k => c j (φ k) * orbitValue (fun u => acts (F u) (v j (φ k) u)))
            atTop (𝓝 (ψ j (hF.toL1 F))) := by
  classical
  let E (j : ι) : Type := integrableOperators (n j)
  letI : ∀ j, SeparableSpace (E j) := fun j => orbit_L1_separable (n j)
  let A (j : ι) (k : ℕ) := AEStronglyMeasurable (v j k) (city _) ∧
      ∀ᵐ u ∂city _, ‖c j k • v j k u‖ ≤ b j
  let L (j : ι) (k : ℕ) : E j →L[ℂ] ℂ :=
    if h : A j k then compensatedFunctional (v j k) h.1 (c j k) h.2 else 0
  have hl (j : ι) : ∀ᶠ k in atTop, ‖L j k‖ ≤ b j := by
    filter_upwards [hb j] with k hk
    rw [show L j k = compensatedFunctional (v j k) hk.1 (c j k) hk.2 from
      dif_pos (show A j k from hk)]
    exact compensatedFunctional_norm_le _ _ _ _
  obtain ⟨ψ,φ,hφ,hψ⟩ := common_subseq E L b hl
  refine ⟨ψ,φ,hφ,fun j => ⟨(hψ j).1,fun F hF => ((hψ j).2 (hF.toL1 F)).congr' ?_⟩⟩
  filter_upwards [hφ.tendsto_atTop.eventually (hb j)] with k hk
  dsimp only [L]
  rw [dif_pos (show A j (φ k) from hk)]
  exact compensatedFunctional_toL1 _ _ _ _ hF

end
end Paper.Occupied
