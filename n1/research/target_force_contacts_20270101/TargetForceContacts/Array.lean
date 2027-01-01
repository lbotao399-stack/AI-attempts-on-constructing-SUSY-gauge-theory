import TargetForceContacts.Exact

/-! Evaluate the force bound with four fitted bilinears in the same array at the same cutoff. -/

namespace TargetForceContacts
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open TargetOverlapRow

theorem force_on_list {p : ℕ → ℝ} {n : ℕ → ℕ → ℕ+} {b : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
    (A : TargetReconstruction.OneArray c p n b e)
    (i j : ℕ) (hc : IsCutoff c) (s : OnSupport (n i j) c)
    (hp : 0 < p i) (hb : 0 < b i j) (v : Bool → ℂ)
    (hv : ∀ k, ∑ u, v u * A.Z i j (.bilinear u) (.bilinear k) = 1)
    {T : ℝ} (hT : ∀ u w, ‖fitted A i j u w‖ ≤ T)
    (x : Paper.Lattice (n i j)) (μ : Fin 4) (a : Fin 3) (r : Fin 4)
    (y : Paper.Lattice (n i j)) (ρ σ t : Fin 4)
    (m : ℕ) (d : 1 + m * 2 < separation y x) :
    ‖physicalForce x μ a r y ρ σ t (b i j) hc‖ ≤
      siteCost m * √(1 + 2 * (3 * (Fintype.card (Paper.Lattice (n i j)) : ℝ) +
        ((∑ u, ‖v u‖)^2 * T) / (8 * (p i / n i j : ℝ)^8))) / b i j := by
  obtain ⟨hx,hprev⟩ := sites x μ y m d
  rw [physical_eq x μ a r y ρ σ t (b i j) hc hx hprev]
  exact on_list A i j hc s hp hb v hv hT x μ a r y ρ σ t m d

end
end TargetForceContacts

#print axioms TargetForceContacts.force_on_list
