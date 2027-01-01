import TargetLocalPairMass.Ball

/-! A one-sided bound on the positive raw pair sum pays for the forward response price. -/

namespace TargetLocalPairMass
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
open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
open TargetBilinearContacts
open TargetReconstruction
variable {p : ℕ → ℝ} {n : ℕ → ℕ → ℕ+} {b : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
variable {h : ℝ}

theorem upper (A : OneArray c p n b e) (hc : IsCutoff c) {m : ℕ} (hp : 0 < p m)
    (hh : 0 < h) (hb : ∀ (X : RawArray p n A.Z) ι, IsBare X A.mix ι → X.Bounded c b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ (r : Bool → ℂ) (B : ℝ),
      (∀ k, ∑ u, r u * A.Z m j (.bilinear u) (.bilinear k) = 1) →
      1 ≤ B → (Fintype.card (Paper.Lattice (n m j)) : ℝ) ≤ B →
      size (p m / n m j) r ≤ B →
      ballSum (n m j) (p m / n m j) (b m j) hc (p m) h ≤ B^2 →
      rowPrice (n m j) (b m j) c ≤ (3+C)*B := by
  obtain ⟨C,k,u⟩ := at_scale A hc hp (show 0 < h/13 by positivity) hb
  refine ⟨12+5*C,by positivity,?_⟩
  filter_upwards [u] with j t r B hr l v f z
  have a := (t r (5*B) hr (by linarith) (by nlinarith) (by linarith)).1
    (ball_cut _ hc _ _ hp hh v z)
  linarith

end
end TargetLocalPairMass

#print axioms TargetLocalPairMass.upper
