import TargetDistinctPairContacts.Adaptive
import TargetDistinctPairContacts.Total

/-! The nonnegative mask attains the absolute-integral bound. On a complementary mask its cost is exactly the missing positive mass. -/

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
include hc in
theorem realizes (hg : ∀ x y, 0 ≤ g x y) (U : GaugeField (N*2)) :
    ‖response β c (fun i j _ => (g i.1 j.1 : ℂ)) U‖ = envelope β c g U := by
  have u : 0 ≤ response β c (fun i j _ => (g i.1 j.1 : ℂ)) U :=
    mul_nonneg (by rw [Complex.nonneg_iff]; norm_num [div_eq_mul_inv]) (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (Complex.nonneg_iff.mpr ⟨hg _ _,rfl⟩)
        (density_nonneg β hc i j U))
  rw [norm_is_real u,response,show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul]
  have w (i j : Slot N) := norm_is_real (density_nonneg β hc i j U)
  simp only [envelope,Complex.re_sum,Complex.re_ofReal_mul,w]

theorem sharp (hg : ∀ x y, 0 ≤ g x y) :
    (∫ U, ‖response β c (fun i j _ => (g i.1 j.1 : ℂ)) U‖ ∂gaugeMeasure (N*2)) =
      windowSum β hc g := by
  simp_rw [realizes β hc g hg]
  exact actual_window β hc g

theorem complement :
    windowSum β hc (fun x y => 1 - g x y) =
      ‖actualCenterSecond N β c‖ - windowSum β hc g := by
  rw [← total β hc]
  simp only [windowSum,sub_mul,Finset.sum_sub_distrib]

theorem optimum (hg : ∀ x y, 0 ≤ g x y) {B : ℝ} :
    (∀ a : Slot N → Slot N → GaugeField (N*2) → ℂ,
      (∀ i j, AEStronglyMeasurable (a i j) (gaugeMeasure (N*2))) →
      (∀ᵐ U ∂gaugeMeasure (N*2), ∀ i j, ‖a i j U‖ ≤ g i.1 j.1) →
      (∫ U, ‖response β c a U‖ ∂gaugeMeasure (N*2)) ≤ B) ↔
    windowSum β hc g ≤ B := by
  constructor
  · intro u
    rw [← sharp β hc g hg]
    exact u _ (fun _ _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ i j => (Complex.norm_of_nonneg (hg i.1 j.1)).le)
  · exact fun v a k w => (adaptive β hc g a k w).2.trans v

end
end TargetDistinctPairContacts

#print axioms TargetDistinctPairContacts.realizes
#print axioms TargetDistinctPairContacts.sharp
#print axioms TargetDistinctPairContacts.complement
#print axioms TargetDistinctPairContacts.optimum
