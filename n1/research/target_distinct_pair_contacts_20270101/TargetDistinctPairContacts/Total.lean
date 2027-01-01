import TargetDistinctPairContacts.Window

/-! The full positive measure has exactly the second coefficient as total mass. -/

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
variable (β : ℝ) (hc : IsCutoff c)
theorem shifted_total (N : ℕ+) :
    shiftedWindow (N := N) β hc (fun _ _ => 1) = (actualShiftSecond N β c).re := by
  have s : ∑ u : Bool, full N u = ∑ x : Paper.Lattice N, massSite x := by
    rw [Fintype.sum_bool,full,full,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => literalBilinears x (trivialField (N*2))
  rw [second_read N β hc, s, pow_two, show (1/8 : ℂ) = ((1/8 : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul,Finset.sum_mul,map_sum,Complex.re_sum]
  unfold shiftedWindow
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum,map_sum,Complex.re_sum]
  simp only [one_mul]

theorem total (N : ℕ+) :
    windowSum (N := N) β hc (fun _ _ => 1) = ‖actualCenterSecond N β c‖ := by
  have m := window β hc (N := N) (fun _ _ => 1) (fun _ => rfl)
  rw [shifted_total] at m
  rw [signed_mass N β hc]
  linarith

theorem dominated (k : Paper.Lattice N → Paper.Lattice N → ℝ) (h : ∀ x y, k x y ≤ 1) :
    windowSum β hc k ≤ ‖actualCenterSecond N β c‖ := by
  rw [← total β hc]
  exact window_mono β hc k h

theorem deficit (g : Paper.Lattice N → Paper.Lattice N → ℝ)
    (u : ∀ x, g x x = 1) :
    ‖actualCenterSecond N β c‖ - windowSum β hc g =
      (actualShiftSecond N β c).re - shiftedWindow β hc g := by
  rw [signed_mass N β hc, window β hc g u]
  ring

end
end TargetDistinctPairContacts

#print axioms TargetDistinctPairContacts.shifted_total
#print axioms TargetDistinctPairContacts.total
#print axioms TargetDistinctPairContacts.dominated
#print axioms TargetDistinctPairContacts.deficit
