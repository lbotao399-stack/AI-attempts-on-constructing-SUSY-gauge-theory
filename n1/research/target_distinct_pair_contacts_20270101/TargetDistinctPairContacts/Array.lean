import TargetDistinctPairContacts.Scale

/-! Apply only the boundedness clause for the same bare array. Constants may depend on the period and radius. -/

namespace TargetDistinctPairContacts
open YM.CF Filter
open Paper hiding factors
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
open TargetReconstruction
variable {p : ℕ → ℝ} {n : ℕ → ℕ → ℕ+} {b : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
variable {h : ℝ}

theorem exterior (X : RawArray p n F) (hc : IsCutoff c) {m : ℕ} (hp : 0 < p m)
    (hh : 0 < h) (hz : ∀ j, Blocks (F m j)) (hb : X.Bounded c b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ (r : Bool → ℂ),
      (∀ k, ∑ u, r u * F m j (.bilinear u) (.bilinear k) = 1) →
      ‖oddMass (n m j) (b m j) c‖ ≤ size (p m / n m j) r * C / 2 ∧
      ‖actualCenterSecond (n m j) (b m j) c‖ -
        localQ (n m j) (p m / n m j) (b m j) hc (p m) h ≤
          1/8 * (size (p m / n m j) r)^2 * C := by
  obtain ⟨C,k,t⟩ := observations X hc hp (show 0 < h/13 by positivity) hz hb
  refine ⟨C,k,?_⟩
  filter_upwards [t] with j w r hr
  exact via_tests _ hc (hz j) (by positivity) hp hh r hr w.1 w.2

theorem exact_scale (A : OneArray c p n b e) (hc : IsCutoff c) {m : ℕ} (hp : 0 < p m)
    (hh : 0 < h) (hb : ∀ (X : RawArray p n A.Z) ι, IsBare X A.mix ι → X.Bounded c b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ j in atTop, ∀ (r : Bool → ℂ),
      (∀ k, ∑ u, r u * A.Z m j (.bilinear u) (.bilinear k) = 1) →
      0 ≤ rowPrice (n m j) (b m j) c - localPrice (n m j) (p m / n m j) (b m j) hc (p m) h ∧
      rowPrice (n m j) (b m j) c - localPrice (n m j) (p m / n m j) (b m j) hc (p m) h ≤
        K * size (p m / n m j) r := by
  obtain ⟨X,ι,hX⟩ := TargetBareTransport.presentation (p := p) A.blocks A.antisymmetric A.turns
  obtain ⟨C,hC,t⟩ := exterior X hc hp hh (A.blocks m) (hb X ι hX)
  refine ⟨(√C+C)/2,by positivity,?_⟩
  filter_upwards [t] with j g r hr
  obtain ⟨o,w⟩ := g r hr
  have u := scalar (nonnegative _ hc _ _ _ _) (size_nonneg (p m / n m j) r) hC o w
  exact ⟨sub_nonneg.mpr (price_lower _ hc _ _ _ _),
    sub_le_iff_le_add'.mpr u⟩

end
end TargetDistinctPairContacts

#print axioms TargetDistinctPairContacts.exterior
#print axioms TargetDistinctPairContacts.exact_scale
