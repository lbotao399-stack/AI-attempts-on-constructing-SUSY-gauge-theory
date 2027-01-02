import TargetThinColours.Physical

/-! A single real budget on the original grid suffices for all fixed centered-list tests. -/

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
open TargetThinPressure
variable {K : ℕ → ℕ → ℕ+} {m : ℕ} {β' : ℕ → ℕ → ℝ}

theorem lower (N : ℕ+) (β : ℝ) (hc : IsCutoff c) {t : ℝ} (ht : 0 ≤ t) :
    ratio N β hc t ≤ (budget N β hc t).re := by
  have h := (bracket N β hc ht).1
  rw [opposite_ratio N β hc] at h
  exact (Complex.le_def.mp h).1

theorem higher (N : ℕ+) (β : ℝ) (hc : IsCutoff c) {t : ℝ} (ht : 0 ≤ t) :
    (budget N β hc t).re ≤ ratio N β hc (3*t) := by
  have h := (bracket N β hc ht).2
  rw [show 3 * (t:ℂ) = ((3*t:ℝ):ℂ) by push_cast; rfl,opposite_ratio N β hc] at h
  exact (Complex.le_def.mp h).1

theorem grid (hc : IsCutoff c) {d : ℝ} (hd : 0 < d)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    {L : ℕ → ℝ} (hL : ∀ i, 2 ≤ L i) {z₀ : ℝ} (hz : 1 ≤ z₀)
    {j : ℕ → ℕ} {x₀ κ B : ℝ}
    (he : ∀ᶠ n in atTop, (K m n : ℝ) = z₀ * ∏ i ∈ Finset.range (j n), L i)
    (hp : ∀ᶠ n in atTop, (budget (K m n) (β' m n) hc
      (radius d (K m n) (x₀ + κ * ∑ i ∈ Finset.range (j n), Real.log (L i)))).re ≤ B) :
    witness hc K β' m := by
  refine selected hc hd hk hL hz (x₀ := x₀) (κ := κ) (B := B) he ?_
  filter_upwards [hp] with n hn
  refine (lower _ _ _ ?_).trans hn
  unfold radius
  positivity

end
end TargetThinColours

#print axioms TargetThinColours.lower
#print axioms TargetThinColours.higher
#print axioms TargetThinColours.grid
