import TargetOverlapRow.Generator

/-! Read the symmetric deletion on one unaltered list, with no independent derivative bound. -/

namespace TargetOverlapRow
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

theorem on_list {p : ℕ → ℝ} {n : ℕ → ℕ → ℕ+} {b : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
    (A : TargetReconstruction.OneArray c p n b e)
    (i j : ℕ) (hc : IsCutoff c) (s : OnSupport (n i j) c)
    (hp : 0 < p i) (hb : 0 < b i j) (v : Bool → ℂ)
    (hv : ∀ k, ∑ u, v u * A.Z i j (.bilinear u) (.bilinear k) = 1)
    {T : ℝ} (hT : ∀ u w, ‖fitted A i j u w‖ ≤ T)
    (x : Paper.Lattice (n i j)) (μ : Fin 4) (a : Fin 3) (r : Fin 4)
    (y : Paper.Lattice (n i j)) (ρ σ t : Fin 4)
    (m : ℕ) (d : 1 + m * 2 < separation y x) :
    ‖normalized x μ a r y ρ σ t (b i j) c‖ ≤
      siteCost m * √(1 + 2 * (3 * (Fintype.card (Paper.Lattice (n i j)) : ℝ) +
        ((∑ u, ‖v u‖)^2 * T) / (8 * (p i / n i j : ℝ)^8))) / b i j := by
  refine (physical_pair x μ a r y ρ σ t hb hc s m d).trans ?_
  apply div_le_div_of_nonneg_right _ hb.le
  apply mul_le_mul_of_nonneg_left _ (nonneg m)
  exact Real.sqrt_le_sqrt (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (array_bound A hc i j s hp v hv hT) (by norm_num)))

end
end TargetOverlapRow

#print axioms TargetOverlapRow.on_list
