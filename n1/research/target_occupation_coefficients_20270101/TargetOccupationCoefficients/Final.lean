import TargetOccupationCoefficients.Excess

/-! Two radii on the same OneArray. The period and measurement width precede the upper constants. Both masses may vary with the cutoff. -/

namespace TargetOccupationCoefficients
open YM.CF Filter
open Paper hiding factors word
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
open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
open TargetBilinearContacts
open TargetLocalPairMass
open TargetDistinctPairContacts
open Polynomial
open TargetReconstruction
variable {p : ℕ → ℝ} {n : ℕ → ℕ → ℕ+} {b : ℕ → ℕ → ℝ} {e : ℕ → ℝ} {h : ℝ}

theorem from_array (A : OneArray c p n b e) (hc : IsCutoff c) {m : ℕ} (hp : 0 < p m)
    (hh : 0 < h) (hb : ∀ (X : RawArray p n A.Z) ι, IsBare X A.mix ι → X.Bounded c b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ (r : Bool → ℂ),
      (∀ k, ∑ u, r u * A.Z m j (.bilinear u) (.bilinear k) = 1) →
      ∀ t R : ℝ, 0 ≤ t → t ≤ R → 0 < R →
      let S := TargetBilinearContacts.size (p m / n m j) r
      let E := excess (n m j) (p m / n m j) (b m j) hc (p m) h
      0 ≤ E t ∧ E t ≤ S*C/2*t + 1/8*S^2*C*t^2 + (t/R)^3 * E R ∧
      (OnSupport (n m j) c → E t ≤ 1/8*S^2*C*t^2 + (t/R)^4 * E R) := by
  obtain ⟨X,ι,hX⟩ := TargetBareTransport.presentation (p := p) A.blocks A.antisymmetric A.turns
  obtain ⟨C,hC,w⟩ := exterior X hc hp hh (A.blocks m) (hb X ι hX)
  refine ⟨C,hC,?_⟩
  filter_upwards [w] with j k r hr t R u v y
  obtain ⟨h₁,h₂⟩ := k r hr
  exact ⟨positive_excess (b m j) hc _ _ _ _ u,
    two_radii _ hc _ _ _ _ u v y h₁ h₂,
    fun s => two_radii_even _ hc s _ _ _ u v y h₂⟩

end
end TargetOccupationCoefficients

#print axioms TargetOccupationCoefficients.from_array
