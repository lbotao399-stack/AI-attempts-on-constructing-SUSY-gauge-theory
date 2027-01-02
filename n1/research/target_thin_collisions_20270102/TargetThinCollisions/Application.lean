import TargetThinCollisions.Estimate
import TargetThinCollisions.Hybrid

/-! Compare the original separated words using finite low orders and one designated pair at every higher order. -/

namespace TargetThinCollisions
noncomputable section
open Finset Filter MeasureTheory TargetMassCoefficients
open Paper
open YM.CF YM.Lattice YM.CF.Lat TargetWardResponse
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
open TargetThinSinglets TargetLocalPairMass TargetDistinctPairContacts TargetOccupationCoefficients
open Classical
variable {j : ℕ}
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
variable {d h a : ℝ}
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {β' : ℕ → ℕ → ℝ} {m n : ℕ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ} {X : RawArray p K F}
variable {r : ℕ → Bool → ℂ}

open TargetThinGluino TargetThinNull TargetThinAnnihilator TargetThinVolume
open TargetGenerationWords
theorem comparison {e : ℕ → ℝ} (A : OneArray c p K β' e) (hc : IsCutoff c)
    (hd : ∀ m, 0 < p m) (hk : ∀ m, Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (X : RawArray p K A.Z) {ι : Bare →ₗ[ℂ] X.R} (aX : IsBare X A.mix ι)
    (h : localSpan A.mix)
    (hZ : ∀ m l k, slow (fun n => (K m n : ℝ)) (fun n => A.Z m n l k))
    (hf : ∀ m, observed (fun n => (K m n : ℝ)) m A.mix)
    (test : ∀ m, ∃ b : ℝ, ∃ hb : 0 < b,
      (∀ j ≤ packing (hd m) hb, scalar c K β' m j) ∧
      ∀ j, packing (hd m) hb < j → ∀ hj : 2 ≤ j,
        upper (fun n => (K m n : ℝ)) (front c K β' hc m (p m) b hj))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (S : ℕ → Word X.R → ℂ) :
    (X.Bounded c β' ↔ ∀ m (w : Word X.R), Separate (p m) w →
      ∀ᶠ t in atTop, ∃ B : ℝ, ∀ᶠ n in atTop, ‖projected X c β' m n t w‖ ≤ B) ∧
    (X.CutoffLimit c β' φ S ↔ ∀ m (w : Word X.R), Separate (p m) w →
      ∀ᶠ t in atTop, Tendsto (fun n => projected X c β' m (φ n) t w)
        atTop (𝓝 (S m w))) := by
  refine scalar_array hc hd hk aX h hZ hf ?_ hφ S
  intro m
  obtain ⟨b,hb,v⟩ := test m
  exact (centered_iff hc (hk m)).mp ((price_criterion hc (hd m) hb (hk m)).mpr v)

end
end TargetThinCollisions

#print axioms TargetThinCollisions.comparison
