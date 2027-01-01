import TargetDistinctPairContacts.Sites

/-! Any real cutoff-dependent mask taking the value one on the diagonal has the same exact correction. -/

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
variable (g : Paper.Lattice N → Paper.Lattice N → ℝ)
def windowSum : ℝ := ∑ x, ∑ y, g x y * intensity β hc x y

theorem window_nonneg (u : ∀ x y, 0 ≤ g x y) : 0 ≤ windowSum β hc g :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (u _ _) (intensity_nonneg β hc x y)

theorem window_mono {k : Paper.Lattice N → Paper.Lattice N → ℝ}
    (u : ∀ x y, g x y ≤ k x y) : windowSum β hc g ≤ windowSum β hc k :=
  Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_right (u _ _) (intensity_nonneg β hc x y)

theorem one_row (u : ∀ x, g x x = 1) (x : Paper.Lattice N) :
    (1/8 : ℝ) * (∑ y, g x y * (read N β c hc (massSite x * massSite y)).re) =
    (∑ y, g x y * intensity β hc x y) - (3 + loadAt β hc x) := by
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm (1/8 : ℝ) (g x _) _, site_pair, mul_sub]
  simp only [Finset.sum_sub_distrib, mul_ite, mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,if_true,u,one_mul]

theorem window (u : ∀ x, g x x = 1) :
    shiftedWindow β hc g = windowSum β hc g -
      3 * (Fintype.card (Paper.Lattice N) : ℝ) - ‖oddMass N β c‖ := by
  rw [shiftedWindow,Finset.mul_sum]
  simp only [one_row β hc g u,Finset.sum_sub_distrib,Finset.sum_add_distrib,load_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,windowSum]
  ring

end
end TargetDistinctPairContacts

#print axioms TargetDistinctPairContacts.windowSum
#print axioms TargetDistinctPairContacts.window_nonneg
#print axioms TargetDistinctPairContacts.window_mono
#print axioms TargetDistinctPairContacts.one_row
#print axioms TargetDistinctPairContacts.window
