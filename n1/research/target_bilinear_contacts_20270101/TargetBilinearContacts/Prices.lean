import TargetBilinearContacts.Original

/-! Quantitative control for any recovering row. The optional application to OneArray uses just the fixed-word bound. -/

namespace TargetBilinearContacts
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

open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
variable {Z : Matrix Paper.Field Paper.Field ℂ}
open TargetReconstruction
variable {p : ℕ → ℝ} {n : ℕ → ℕ → ℕ+} {b : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
theorem singleton_cost {a β T : ℝ} (ha : 0 < a) (hc : IsCutoff c) (h : Blocks Z)
    (r : Bool → ℂ) (hr : ∀ k, ∑ u, r u * Z (.bilinear u) (.bilinear k) = 1)
    (hT : ∀ u, ‖singleMode N a β c Z u‖ ≤ T) :
    ‖oddMass N β c‖ ≤ ((∑ u, ‖r u‖) * T) / (2 * a^4) := by
  have g := congrArg norm (single_match N a β hc h r hr)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le, norm_mul,
    norm_div, norm_one, Complex.norm_ofNat] at g
  have w := norm_sum_le (s := Finset.univ) (fun u => r u * singleMode N a β c Z u)
  have t : (∑ u, ‖r u * singleMode N a β c Z u‖) ≤ (∑ u, ‖r u‖) * T := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun u _ => (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (hT u) (norm_nonneg _))
  apply (le_div_iff₀ (by positivity : 0 < 2 * a^4)).2
  linarith [w.trans t]

theorem fixed_period (A : OneArray c p n b e) (hc : IsCutoff c)
    (m : ℕ) (hp : 0 < p m)
    (h : ∀ (X : RawArray p n A.Z) ι, IsBare X A.mix ι → X.Bounded c b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ r : Bool → ℂ,
      (∀ k, ∑ u, r u * A.Z m j (.bilinear u) (.bilinear k) = 1) →
      ‖oddMass (n m j) (b m j) c‖ ≤
        ((∑ u, ‖r u‖) * C) / (2 * (p m / n m j : ℝ)^4) := by
  obtain ⟨X,ι,hX⟩ := TargetBareTransport.presentation (p := p) A.blocks A.antisymmetric A.turns
  obtain ⟨C,hC,t⟩ := two_bounds X hc hp (A.blocks m) (h X ι hX)
  refine ⟨C,hC,?_⟩
  filter_upwards [t] with j hj r hr
  exact singleton_cost (by positivity) hc (A.blocks m j) r hr hj

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.singleton_cost
#print axioms TargetBilinearContacts.fixed_period
