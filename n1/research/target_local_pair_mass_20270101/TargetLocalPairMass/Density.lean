import TargetLocalPairMass.Ordered

/-! Nonnegative ordered insertions with the exact opposite seams, weight and original massless vacuum. -/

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
theorem weight_nonneg (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2))
    (l : List (Slot N)) :
    0 ≤ nativeDensity β c (factors l) U / vacuumZ N β c := by
  by_cases hw : wilsonWeight β c U = 0
  · simp [nativeDensity,hw]
  have g := (wilsonFamily N β hc).regular U hw
  have w : 0 ≤ (wilsonWeight β c U : ℂ) :=
    Complex.nonneg_iff.mpr ⟨(wilsonFamily N β hc).nonneg U, rfl⟩
  have r := unshifted (opposite N) (fermionLinks U) g l
  have p : 0 ≤ nativeDensity β c (factors l) U / massIntegral N := by
    rw [nativeDensity,mul_div_assoc]
    exact mul_nonneg w r
  rw [← div_div_div_cancel_right₀ (mass_ne (N := N))]
  exact mul_nonneg p (inv_nonneg.mpr (mass_cost β hc).le)

theorem read_nonneg (β : ℝ) (hc : IsCutoff c) (l : List (Slot N)) :
    0 ≤ read N β c hc (factors l) := by
  change 0 ≤ (∫ U, nativeDensity β c (factors l) U ∂gaugeMeasure (N*2)) / vacuumZ N β c
  rw [← integral_div]
  exact integral_nonneg fun U => weight_nonneg β hc U l

theorem coloured {ι : Type*} [Fintype ι] (β : ℝ) (hc : IsCutoff c)
    (l : List (Slot N)) (w : ι → ℝ) (k : ι → List (Slot N))
    (hw : ∀ i, 0 ≤ w i) :
    0 ≤ read N β c hc (factors l * ∑ i, (w i : ℂ) • factors (k i)) := by
  rw [Finset.mul_sum,map_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [mul_smul_comm,map_smul,smul_eq_mul]
  have e : factors l * factors (k i) = factors (l ++ k i) := by
    simp [factors]
  rw [e]
  exact mul_nonneg (Complex.nonneg_iff.mpr ⟨hw i,rfl⟩) (read_nonneg β hc _)

end
end TargetLocalPairMass

#print axioms TargetLocalPairMass.weight_nonneg
#print axioms TargetLocalPairMass.read_nonneg
#print axioms TargetLocalPairMass.coloured
