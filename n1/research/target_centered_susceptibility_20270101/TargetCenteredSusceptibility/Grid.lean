import TargetCenteredSusceptibility.Array

/-! One trace profile works on every compatible array, with the original field labels, trace coefficient and volume. -/

namespace TargetCenteredSusceptibility
open Paper Filter MeasureTheory Polynomial
open scoped Matrix.Norms.L2Operator ComplexOrder BigOperators Topology
open DoubledMassNativeJets DoubledMassNativePhase DoubledMassNativeReparam
open DoubledMassTarget DoubledMassNativeIntegrability
noncomputable section
open TargetReconstruction
variable {N : ℕ+} {c : SU2 → ℝ}
variable {Z : Matrix Paper.Field Paper.Field ℂ}

theorem all_grids :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ R > (0:ℝ), ∀ r ∈ Set.Ioc (0:ℝ) R,
      IsCutoff (collar r) ∧
      ∀ (p : ℕ → ℝ) (n : ℕ → ℕ → ℕ+) (b : ℕ → ℕ → ℝ) (e : ℕ → ℝ),
      (∀ i j, ∃ M : ℕ+, n i j = M*2*B) →
      ∀ (A : OneArray (collar r) p n b e) (i j : ℕ),
        (∀ t : ℂ, (nativePoly (n i j) (b i j) (collar r) true).eval t =
          actualCenterPartition (n i j) (b i j) (collar r) t) ∧
        (nativePoly (n i j) (b i j) (collar r) true).coeff 2 = arrayCenterSecond A i j ∧
        ((p i / n i j : ℝ) : ℂ)^8 * minor (A.Z i j)^2 *
          (arrayCenterSecond A i j - 3 * (Fintype.card (Lattice (n i j)) : ℂ)) =
        (1/8 : ℂ) * ∑ u, ∑ v, weight (A.Z i j) u * weight (A.Z i j) v * fitted A i j u v := by
  obtain ⟨d,g⟩ := radii
  refine ⟨d,fun B hB => ?_⟩
  obtain ⟨R,hR,f⟩ := g B hB
  refine ⟨R,hR,fun r hr => ?_⟩
  obtain ⟨hc,s⟩ := f r hr
  refine ⟨hc,fun p n b e size A i j =>
    ⟨center_all _ _ hc, center_second_coeff _ _ _,cofactor_value A hc i j ?_⟩⟩
  obtain ⟨M,w⟩ := size i j
  rw [w]
  exact s M

end
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.all_grids
