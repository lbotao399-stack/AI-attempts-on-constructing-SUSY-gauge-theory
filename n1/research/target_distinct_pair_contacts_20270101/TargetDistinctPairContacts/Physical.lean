import TargetDistinctPairContacts.Distinct

/-! Pointwise positivity and integration on the same massless opposite-seam history, with no zero-mode division. -/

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
theorem pointwise (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2))
    (l : List (Slot N)) (hl : l.Nodup) {t : ℝ} (p : 0 ≤ t) (q : t ≤ 1) :
    0 ≤ nativeDensity β c (word l t) U / vacuumZ N β c := by
  by_cases hw : wilsonWeight β c U = 0
  · simp [nativeDensity,hw]
  have g := (wilsonFamily N β hc).regular U hw
  have w : 0 ≤ (wilsonWeight β c U : ℂ) :=
    Complex.nonneg_iff.mpr ⟨(wilsonFamily N β hc).nonneg U,rfl⟩
  have k : 0 ≤ nativeDensity β c (word l t) U / massIntegral N := by
    rw [nativeDensity,mul_div_assoc]
    exact mul_nonneg w (distinct (opposite N) (fermionLinks U) g l hl p q)
  rw [← div_div_div_cancel_right₀ (mass_ne (N := N))]
  exact mul_nonneg k (inv_nonneg.mpr (mass_cost β hc).le)

theorem physical (β : ℝ) (hc : IsCutoff c) (l : List (Slot N)) (hl : l.Nodup)
    {t : ℝ} (p : 0 ≤ t) (q : t ≤ 1) :
    0 ≤ read N β c hc (word l t) := by
  change 0 ≤ (∫ U, nativeDensity β c (word l t) U ∂gaugeMeasure (N*2)) / vacuumZ N β c
  rw [← integral_div]
  exact integral_nonneg fun U => pointwise β hc U l hl p q

theorem each (β : ℝ) (hc : IsCutoff c) (i : Slot N) :
    0 ≤ read N β c hc (mark i 1) := by
  simpa [word] using physical β hc [i] (by simp) zero_le_one le_rfl

theorem apart (β : ℝ) (hc : IsCutoff c) {i j : Slot N} (h : i ≠ j) :
    0 ≤ read N β c hc (mark i 1 * mark j 1) := by
  simpa [word] using physical β hc [i,j] (by simp [h]) zero_le_one le_rfl

end
end TargetDistinctPairContacts

#print axioms TargetDistinctPairContacts.pointwise
#print axioms TargetDistinctPairContacts.physical
#print axioms TargetDistinctPairContacts.each
#print axioms TargetDistinctPairContacts.apart
