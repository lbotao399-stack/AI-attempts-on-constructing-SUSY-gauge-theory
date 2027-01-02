import TargetThinColours.Tagged

/-! The full positive tagged budget bounds the actual mass evaluation with no change to the fitting or divisor. -/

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
open Polynomial
def amplitude (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (j : ℕ) :=
  labelled N β hc j / (j.factorial : ℂ)

theorem compare_degree (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (j : ℕ) :
    (nativePoly N β c true).coeff j ≤ amplitude N β hc j ∧
    amplitude N β hc j ≤ (nativePoly N β c true).coeff j * 3^j := by
  have hf : (0:ℂ) < (j.factorial:ℂ) := by exact_mod_cast j.factorial_pos
  obtain ⟨l,u⟩ := triple N β hc j
  rw [amplitude,le_div_iff₀ hf,div_le_iff₀ hf]
  exact ⟨by rw [mul_comm];exact l,u.trans_eq (by ring)⟩

theorem amplitude_nonneg (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (j : ℕ) :
    0 ≤ amplitude N β hc j :=
  (polynomial_nonneg N β hc j).trans (compare_degree N β hc j).1

theorem beyond (N : ℕ+) (β : ℝ) (hc : IsCutoff c) {j : ℕ}
    (g : (nativePoly N β c true).natDegree < j) : amplitude N β hc j = 0 := by
  apply le_antisymm _ (amplitude_nonneg N β hc j)
  exact (compare_degree N β hc j).2.trans_eq (by rw [coeff_eq_zero_of_natDegree_lt g,zero_mul])

def budget (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (z : ℂ) :=
  ∑ j ∈ range ((nativePoly N β c true).natDegree + 1), amplitude N β hc j * z^j

theorem bracket (N : ℕ+) (β : ℝ) (hc : IsCutoff c) {t : ℝ} (ht : 0 ≤ t) :
    actualCenterPartition N β c t ≤ budget N β hc t ∧
    budget N β hc t ≤ actualCenterPartition N β c (3*(t:ℂ)) := by
  rw [← center_all N β hc,← center_all N β hc,budget,
    Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  have h : ∀ j : ℕ, 0 ≤ (t:ℂ)^j := fun j => pow_nonneg (by exact_mod_cast ht) _
  constructor
  · exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (compare_degree N β hc j).1 (h j)
  refine sum_le_sum fun j _ => ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (compare_degree N β hc j).2 (h j)

end
end TargetThinColours

#print axioms TargetThinColours.amplitude
#print axioms TargetThinColours.compare_degree
#print axioms TargetThinColours.amplitude_nonneg
#print axioms TargetThinColours.beyond
#print axioms TargetThinColours.budget
#print axioms TargetThinColours.bracket
