import TargetBilinearContacts.Point

/-! The whole lower triangle at fixed massless normalization, including both odd and even centered coefficients. -/

namespace TargetBilinearContacts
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
open TargetOverlapRow
open TargetForceContacts

open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
theorem triangle (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (r : ℕ) (hr : r ≤ pfDegree N) :
    (nativePoly N β c false).coeff r =
      ∑ j ∈ Finset.range (r+1), (nativePoly N β c true).coeff j *
        (((pfDegree N - j).choose (r-j) : ℕ) : ℂ) := by
  have b := fun j => TargetCenteredSusceptibility.integrable N β hc true j
  rw [native_coeff _ _ _ _ _ (card_limit hr)]
  simp_rw [show jetDensity (N := N) β c false r =
    fun U => ∑ j ∈ Finset.range (r+1), jetDensity β c true j U *
      (((pfDegree N - j).choose (r-j) : ℕ) : ℂ) from
    funext fun U => triangular_point β hc U r hr]
  rw [integral_finsetSum _ fun j _ => (b j).mul_const _, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [integral_mul_const, native_coeff _ _ _ _ _ (card_limit (u.trans hr))]
  ring

theorem additive_first (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    rawAddFirst N β c = (pfDegree N : ℂ) + (nativePoly N β c true).coeff 1 := by
  rw [← raw_first_coeff, triangle _ _ hc _ (le_trans (by decide : 1 ≤ 2) (degree_two N))]
  simp [Finset.sum_range_succ, zero_coeff N β hc]

theorem additive_second (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    rawAddSecond N β c = ((pfDegree N).choose 2 : ℂ) +
      ((pfDegree N : ℂ) - 1) * (nativePoly N β c true).coeff 1 + actualCenterSecond N β c := by
  have h : 1 ≤ pfDegree N := (by decide : 1 ≤ 2).trans (degree_two N)
  rw [← raw_second_coeff, triangle _ _ hc _ (degree_two N), ← center_second_coeff]
  simp [Finset.sum_range_succ, zero_coeff N β hc, Nat.cast_sub h, mul_comm]

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.triangle
#print axioms TargetBilinearContacts.additive_first
#print axioms TargetBilinearContacts.additive_second
