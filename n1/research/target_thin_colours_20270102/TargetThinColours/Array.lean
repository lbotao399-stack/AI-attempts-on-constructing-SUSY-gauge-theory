import TargetThinColours.Witness

/-! The finite physical prices refer to the original raw array at all periods, with its original matrix and cutoff subsequence. -/

namespace TargetThinColours
noncomputable section
open Finset Filter MeasureTheory TargetMassCoefficients
open Paper hiding word factors
open YM.CF YM.Lattice YM.CF.Lat TargetWardResponse
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
open TargetThinCollisions TargetThinSinglets TargetLocalPairMass TargetDistinctPairContacts TargetOccupationCoefficients
open Classical
variable {j : ℕ}
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
open TargetThinPressure TargetGenerationWords TargetThinNull TargetThinGluino TargetThinAnnihilator
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {W : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K W} {m : ℕ} {β' : ℕ → ℕ → ℝ}
  {F : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}

theorem array (hc : IsCutoff c) (hd : ∀ m, 0 < p m)
    (hk : ∀ m, Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (aX : IsBare X F ι) (h : localSpan F)
    (hZ : ∀ m l k, slow (fun n => (K m n : ℝ)) (fun n => W m n l k))
    (hf : ∀ m, observed (fun n => (K m n : ℝ)) m F)
    (t : ℕ → ℕ → ℝ) (ht : ∀ m, ∀ᶠ n in atTop, 0 < t m n ∧ t m n ≤ 1)
    (hi : ∀ m, slow (fun n => (K m n : ℝ)) (fun n => (t m n)⁻¹))
    (hv : ∀ m, slow (fun n => (K m n : ℝ)) (fun n =>
      ∫ U, envelope (N:=K m n) (β' m n) c (t m n) U ∂gaugeMeasure (K m n * 2)))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (S : ℕ → Word X.R → ℂ) :
    (X.Bounded c β' ↔ ∀ m (w : Word X.R), Separate (p m) w →
      ∀ᶠ k in atTop, ∃ B : ℝ, ∀ᶠ n in atTop, ‖projected X c β' m n k w‖ ≤ B) ∧
    (X.CutoffLimit c β' φ S ↔ ∀ m (w : Word X.R), Separate (p m) w →
      ∀ᶠ k in atTop, Tendsto (fun n => projected X c β' m (φ n) k w)
        atTop (𝓝 (S m w))) := by
  refine same_array hc hd hk aX h hZ hf (fun m => same_radius hc (ht m) (hi m) ?_) hφ S
  simpa only [integral_envelope _ _ hc] using hv m

end
end TargetThinColours

#print axioms TargetThinColours.array
