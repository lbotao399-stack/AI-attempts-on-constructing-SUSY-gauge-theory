import TargetWardResponse.Uniform

/-! One fixed array. On the stated support the four ordered fitted measurements give the force term. -/

namespace TargetWardResponse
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
open TargetForceContacts

theorem response_on_list {p : ℕ → ℝ} {n : ℕ → ℕ → ℕ+} {b : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
    (A : TargetReconstruction.OneArray c p n b e)
    (i j : ℕ) (hc : IsCutoff c) (s : OnSupport (n i j) c)
    (hp : 0 < p i) (v : Bool → ℂ)
    (hv : ∀ k, ∑ u, v u * A.Z i j (.bilinear u) (.bilinear k) = 1)
    {T : ℝ} (hT : ∀ u w, ‖fitted A i j u w‖ ≤ T)
    (x : Paper.Lattice (n i j)) (α : Fin 4)
    (y : Paper.Lattice (n i j)) (ρ σ t : Fin 4)
    (m : ℕ) (d : 1 + m * 2 < separation y x) :
    ‖expectation (b i j) c (insertion x α y ρ σ t (b i j)
      (wilsonFamily (n i j) (b i j) hc))‖ ≤
      forceCost m (3 * (Fintype.card (Paper.Lattice (n i j)) : ℝ) +
        ((∑ u, ‖v u‖)^2 * T) / (8 * (p i / n i j : ℝ)^8)) + shiftCost (b i j) m :=
  (response_bound x α y ρ σ t (b i j) hc s m d).2.trans
    (add_le_add (force_mono m (array_bound A hc i j s hp v hv hT)) le_rfl)

end
end TargetWardResponse

#print axioms TargetWardResponse.response_on_list
