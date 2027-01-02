import TargetThinColours.Singlet

/-! Original root tuples admit exactly the assignments counted by the three independent square-zero tags. -/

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
def labelled (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (j : ℕ) :=
  ∑ v ∈ TargetThinCollisions.injective N j, cost β hc ((split N j v).1)

theorem labelled_eq (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (j : ℕ) :
    labelled N β hc j = ∑ r : Fin j → Root N, ((choices r).card : ℂ) * cost β hc r := by
  unfold labelled
  rw [decompose]
  refine sum_congr rfl fun r _ => ?_
  change ∑ _u ∈ choices r, cost β hc r = _
  rw [sum_const,nsmul_eq_mul]

theorem card_bound (r : Fin j → Root N) : (choices r).card ≤ 3 ^ j := by
  simpa [Fintype.card_fun] using card_le_univ (choices r)

theorem cost_bound (β : ℝ) (hc : IsCutoff c) (r : Fin j → Root N) :
    cost β hc r ≤ ((choices r).card : ℂ) * cost β hc r ∧
      ((choices r).card : ℂ) * cost β hc r ≤ (3 : ℂ)^j * cost β hc r := by
  have hp := cost_ge β hc r
  refine ⟨?_,mul_le_mul_of_nonneg_right (by exact_mod_cast card_bound r) hp⟩
  rcases (choices r).eq_empty_or_nonempty with e|e
  · simp only [cost_sum,e,sum_empty,mul_zero,le_refl]
  have h1 : (1:ℂ) ≤ (choices r).card := by exact_mod_cast card_pos.mpr e
  exact le_mul_of_one_le_left hp h1

theorem triple (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (j : ℕ) :
    (j.factorial : ℂ) * (nativePoly N β c true).coeff j ≤ labelled N β hc j ∧
    labelled N β hc j ≤ (3 : ℂ)^j * ((j.factorial : ℂ) * (nativePoly N β c true).coeff j) := by
  rw [← sum_roots N β hc j,labelled_eq,Finset.mul_sum]
  exact ⟨sum_le_sum fun r _ => (cost_bound β hc r).1, sum_le_sum fun r _ => (cost_bound β hc r).2⟩

end
end TargetThinColours

#print axioms TargetThinColours.labelled
#print axioms TargetThinColours.labelled_eq
#print axioms TargetThinColours.card_bound
#print axioms TargetThinColours.cost_bound
#print axioms TargetThinColours.triple
