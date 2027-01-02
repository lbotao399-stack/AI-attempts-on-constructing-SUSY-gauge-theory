import Su2Joint.Conditional
import Su2Iteration.Response

/-! Gaussian integration obeys deletion and multiplication on the entire input algebra, with the mean and the contracted noise in separate factors. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open CliffordAlgebra
variable {I J : Type} {X Y : Type} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]

theorem delete_linear (T : X →ₗ[ℂ] Y) (d : Module.Dual ℂ Y) (p : ExteriorAlgebra ℂ X) :
    contractLeft d (ExteriorAlgebra.map T p) =
      ExteriorAlgebra.map T (contractLeft (d.comp T) p) := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap z => rw [AlgHom.commutes,contractLeft_algebraMap,contractLeft_algebraMap,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | ι_mul a v ha =>
    rw [map_mul (ExteriorAlgebra.map T),show ExteriorAlgebra.map T (ι _ v) = ι _ (T v)
      from ExteriorAlgebra.map_apply_ι T v,contractLeft_ι_mul,ha,contractLeft_ι_mul,
      map_sub,map_smul,map_mul (ExteriorAlgebra.map T),
      show ExteriorAlgebra.map T (ι _ v) = ι _ (T v) from ExteriorAlgebra.map_apply_ι T v]
    rfl

variable (A : Test I →ₗ[ℂ] Split n J)

theorem gaussian_unit_map : gaussianMap A 1 = 1 := by
  change expectation n J (ExteriorAlgebra.map A 1) = _
  rw [map_one,expect_one]

theorem gaussian_rule (u : Test I) (p : Bra I) :
    gaussianMap A (gen u * p) =
      gen (A u).2 * gaussianMap A p + gaussianMap A (contractLeft ((cov n J (A u)).comp A) p) := by
  change expectation n J (ExteriorAlgebra.map A (gen u * p)) = _
  rw [map_mul,show ExteriorAlgebra.map A (gen u) = ι _ (A u)
      from ExteriorAlgebra.map_apply_ι A u,expect_step,delete_linear]
  rfl

theorem gaussian_delete (d : Module.Dual ℂ (Test J)) (p : Bra I) :
    contractLeft d (gaussianMap A p) =
      gaussianMap A (contractLeft ((d.comp (LinearMap.snd ℂ _ _)).comp A) p) := by
  simp only [gaussianMap,expectation,LinearMap.comp_apply,AlgHom.toLinearMap_apply]
  rw [delete_linear,← changeForm_contractLeft,delete_linear]

theorem gaussian_letter (u : Test I) : gaussianMap A (gen u) = gen (A u).2 := by
  have h := gaussian_rule A u 1
  rw [mul_one,gaussian_unit_map,mul_one,contractLeft_one,map_zero,add_zero] at h
  exact h

theorem gaussian_pair_map (u v : Test I) :
    gaussianMap A (gen u * gen v) = gen (A u).2 * gen (A v).2 +
      contactForm n (A u).1 (A v).1 • (1 : Bra J) := by
  have he : contractLeft ((cov n J (A u)).comp A) (gen v) =
      contactForm n (A u).1 (A v).1 • (1 : Bra I) :=
    (contractLeft_ι _ _ _).trans (Algebra.algebraMap_eq_smul_one _)
  rw [gaussian_rule,gaussian_letter,he,map_smul,gaussian_unit_map]

end XuGap.Su2Construction.Joint
end
