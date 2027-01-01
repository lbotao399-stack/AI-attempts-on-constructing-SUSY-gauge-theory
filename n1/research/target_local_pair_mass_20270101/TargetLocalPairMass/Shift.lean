import TargetLocalPairMass.Sum

/-! Pointwise bookkeeping of both scalar contacts. The shifted product is a single Grassmann word. -/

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
variable (β : ℝ) (hc : IsCutoff c)
variable (g : Paper.Lattice N → Paper.Lattice N → ℝ)
def rawWindow : ℝ :=
  (1/8 : ℝ) * ∑ x, ∑ y, g x y * joint β hc x y

def shiftedWindow : ℝ :=
  (1/8 : ℝ) * ∑ x, ∑ y, g x y * (read N β c hc (massSite x * massSite y)).re

theorem expand_shift (x y : Paper.Lattice N) :
    (read N β c hc (massSite x * massSite y)).re =
      joint β hc x y - 12 * marginal β hc x - 12 * marginal β hc y + 144 := by
  rw [massSite,massSite,sub_mul,mul_sub,mul_sub,smul_mul_assoc,
    mul_smul_comm,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,one_mul,
    map_sub,map_sub,map_sub,map_smul,map_smul,map_smul,map_smul,unit_read]
  simp [joint,marginal,Complex.mul_re]
  ring

theorem rawWindow_nonneg (w : ∀ x y, 0 ≤ g x y) : 0 ≤ rawWindow β hc g :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => mul_nonneg (w x y) (joint_nonneg β hc x y))

theorem rawWindow_mono {f : Paper.Lattice N → Paper.Lattice N → ℝ}
    (w : ∀ x y, g x y ≤ f x y) : rawWindow β hc g ≤ rawWindow β hc f :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (w x y) (joint_nonneg β hc x y))
    (by norm_num)

end
end TargetLocalPairMass

#print axioms TargetLocalPairMass.rawWindow
#print axioms TargetLocalPairMass.shiftedWindow
#print axioms TargetLocalPairMass.expand_shift
#print axioms TargetLocalPairMass.rawWindow_nonneg
#print axioms TargetLocalPairMass.rawWindow_mono
