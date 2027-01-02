import TargetThinSinglets.Witness

/-! Using one full probe, without assuming boundedness of the unknown words. The input and the tested array may use different bare presentations. -/

namespace TargetThinSinglets
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {β' : ℕ → ℕ → ℝ} {m n : ℕ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ} {X : RawArray p K F}
variable {r : ℕ → Bool → ℂ}
open TargetThinGluino TargetThinNull TargetThinAnnihilator TargetThinVolume
open TargetGenerationWords
theorem full_comparison {e : ℕ → ℝ} (A : OneArray c p K β' e) (hc : IsCutoff c)
    (hd : ∀ m, 0 < p m) (hk : ∀ m, Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (Y X : RawArray p K A.Z) {ι : Bare →ₗ[ℂ] X.R} (aX : IsBare X A.mix ι)
    (h : localSpan A.mix)
    (hZ : ∀ m l k, slow (fun n => (K m n : ℝ)) (fun n => A.Z m n l k))
    (hf : ∀ m, observed (fun n => (K m n : ℝ)) m A.mix)
    (test : ∀ m, ∃ v : ℕ → Bool → ℂ, (∀ᶠ n in atTop, recovery (A.Z m n) (v n)) ∧
      ∀ j, upper (fun n => (K m n : ℝ)) (sample Y c β' (hd m) v j))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (S : ℕ → Word X.R → ℂ) :
    (X.Bounded c β' ↔ ∀ m (w : Word X.R), Separate (p m) w →
      ∀ᶠ t in atTop, ∃ B : ℝ, ∀ᶠ n in atTop, ‖projected X c β' m n t w‖ ≤ B) ∧
    (X.CutoffLimit c β' φ S ↔ ∀ m (w : Word X.R), Separate (p m) w →
      ∀ᶠ t in atTop, Tendsto (fun n => projected X c β' m (φ n) t w)
        atTop (𝓝 (S m w))) := by
  refine scalar_array hc hd hk aX h hZ hf ?_ hφ S
  intro m j
  obtain ⟨v,hr,g⟩ := test m
  exact (finite_test Y hc (hd m) (hk m) (Eventually.of_forall (A.blocks m)) hr j).mpr
    (fun i _ => g i) j le_rfl

end
end TargetThinSinglets

#print axioms TargetThinSinglets.full_comparison
