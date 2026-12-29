import XuGap.WardGaussianPath
import XuGap.WardExterior
import XuGap.ContactRecursion

/-!
# Differentiation after the original contact transformation

This identifies the finite insertion on the centered polynomial itself.
The paired change of variables is independent of the gauge configuration.
-/

noncomputable section
open Filter Finset
open scoped Matrix BigOperators Topology
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured

variable {I : Type}

theorem tilt_front (u : Test I) (a : Bra I) :
    tilt (gen u * a) = (-Complex.I) • (gen u * tilt a) := by
  rw [gen,tilt]
  simp only [AlgHom.toLinearMap_apply,map_mul,ExteriorAlgebra.map_apply_ι,
    LinearMap.smul_apply,LinearMap.id_apply,map_smul,Algebra.smul_mul_assoc]

variable {n : ℕ} [NeZero n]

theorem spin_separate (u : Test (Slot n)) (a : Bra (Slot n)) :
    sourceAction (auxiliary n) ((physicalFrame n).Z u a) =
      -(gen u * sourceAction (auxiliary n) a) := by
  change sourceAction (auxiliary n) (-(gen u * a) + leftErase (u ᵥ* charge) a) = _
  rw [map_add,map_neg,auxiliary_shear.prepend,erase_neg,map_neg]
  abel

theorem twist_first (u : Test (Slot n)) (a : Bra (Slot n)) :
    twisted (auxiliary n) ((physicalFrame n).Z u a) =
      Complex.I • (gen u * twisted (auxiliary n) a) := by
  rw [twisted,LinearMap.comp_apply,spin_separate,map_neg,tilt_front,
      neg_smul,neg_neg,LinearMap.comp_apply]

theorem twist_second (u v : Test (Slot n)) (a : Bra (Slot n)) :
    twisted (auxiliary n) ((physicalFrame n).spin u v a) =
      -(twisted (auxiliary n) a * (gen u * gen v)) := by
  rw [Frame.spin,LinearMap.comp_apply,twist_first,twist_first,
    Algebra.mul_smul_comm,smul_smul,Complex.I_mul_I,neg_one_smul,← mul_assoc,even_pair]

#print axioms XuGap.Measured.tilt_front
#print axioms XuGap.Measured.spin_separate
#print axioms XuGap.Measured.twist_first
#print axioms XuGap.Measured.twist_second

end XuGap.Measured
