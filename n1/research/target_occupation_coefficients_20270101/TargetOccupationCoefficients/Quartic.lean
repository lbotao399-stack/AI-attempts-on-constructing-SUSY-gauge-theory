import TargetOccupationCoefficients.Filtered

/-! With the index support, the remainder after the two-pair term gains four powers of the radius ratio. -/

namespace TargetOccupationCoefficients
open YM.CF Filter
open Paper hiding factors word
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
open TargetDistinctPairContacts
open Polynomial
variable (β : ℝ) (hc : IsCutoff c)

include hc in
theorem shrink_odd (s : OnSupport N c) (k : ℕ) (ho : Odd k)
    {t R : ℝ} (p : 0 ≤ t) (q : t ≤ R) (u : 0 < R) :
    remainderCost N β c k t ≤ (t/R)^(k+1) * remainderCost N β c k R := by
  rw [remainderCost,remainderCost,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  by_cases h : j = k
  · subst j
    rw [support_even β hc s k ho,norm_zero,zero_mul,zero_mul,mul_zero]
  have d := Nat.succ_le_of_lt (lt_of_le_of_ne (Finset.mem_Ico.mp hj).1 (Ne.symm h))
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have e := pow_le_pow_of_le_one (div_nonneg p u.le) ((div_le_one u).mpr q) d
  have w := mul_le_mul_of_nonneg_right e (pow_nonneg u.le j)
  rwa [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ u.ne')] at w

include hc in
theorem quartic (s : OnSupport N c) (v : List (Slot N) → GaugeField (N*2) → ℂ)
    (m : ∀ a ∈ orderedSets (roster N), AEStronglyMeasurable (v a) (gaugeMeasure (N*2)))
    {t R : ℝ} (p : 0 ≤ t) (q : t ≤ R) (u : 0 < R)
    (h : ∀ᵐ U ∂gaugeMeasure (N*2), ∀ a ∈ orderedSets (roster N), 3 ≤ a.length → ‖v a U‖ ≤ t^a.length) :
    ∫ U, ‖residual β c 3 v U‖ ∂gaugeMeasure (N*2) ≤
      (t/R)^4 * (‖actualCenterPartition N β c (R:ℂ)‖ - 1 - ‖actualCenterSecond N β c‖ * R^2) := by
  have y := ((residual_bound β hc 3 v m h).2.trans (shrink_odd β hc s 3 (by decide) p q u))
  rw [beyond_two β hc N u.le, oddMass,support_even β hc s 1 odd_one,norm_zero,zero_mul,
    sub_zero] at y
  exact y

end
end TargetOccupationCoefficients

#print axioms TargetOccupationCoefficients.shrink_odd
#print axioms TargetOccupationCoefficients.quartic
