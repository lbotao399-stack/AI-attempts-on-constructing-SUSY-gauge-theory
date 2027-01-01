import Su2Block.Mixed

/-! Deletion on a translated polynomial never contracts the untouched fine spectator. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open CliffordAlgebra

variable {m : ℕ}

theorem fine_delete (w : Mixed n m) (q : Bra (Slot m)) :
    contractLeft (noise n m w) (ExteriorAlgebra.map (includeFine n m) q) = 0 := by
  induction q using CliffordAlgebra.left_induction with
  | algebraMap z => rw [AlgHom.commutes,contractLeft_algebraMap]
  | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | ι_mul a v ha =>
    rw [map_mul,show ExteriorAlgebra.map (includeFine n m) (ι _ v) = ι _ (includeFine n m v)
      from ExteriorAlgebra.map_apply_ι _ _,contractLeft_ι_mul,ha,mul_zero,sub_zero]
    change contactForm n w.1 0 • _ = _
    rw [map_zero,zero_smul]

theorem fine_integral (n : ℕ) (c : ℂ) (q : Bra (Slot m)) :
    integrateNoise n m c (ExteriorAlgebra.map (includeFine n m) q) = q := by
  induction q using CliffordAlgebra.left_induction with
  | algebraMap z =>
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,map_smul,integrate_one,
      Algebra.algebraMap_eq_smul_one]
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | ι_mul a v ha =>
    rw [map_mul,show ExteriorAlgebra.map (includeFine n m) (ι _ v) = ι _ (includeFine n m v)
      from ExteriorAlgebra.map_apply_ι _ _,integrate_step,fine_delete,map_zero,smul_zero,add_zero,ha]
    rfl

theorem shifted_delete (T : Test (Slot n) →ₗ[ℂ] Test (Slot m)) (u : Test (Slot n))
    (p : Bra (Slot n)) (q : Bra (Slot m)) :
    contractLeft (noise n m (jointRow T u))
      (ExteriorAlgebra.map (jointRow T) p * ExteriorAlgebra.map (includeFine n m) q) =
    ExteriorAlgebra.map (jointRow T) (contractLeft (contactForm n u) p) *
        ExteriorAlgebra.map (includeFine n m) q := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap z =>
    rw [AlgHom.commutes,contractLeft_algebraMap_mul,fine_delete,contractLeft_algebraMap,
      map_zero,zero_mul,mul_zero]
  | add a b ha hb =>
    rw [map_add,add_mul,map_add,ha,hb,map_add,map_add,add_mul]
  | ι_mul a v ha =>
    rw [map_mul (ExteriorAlgebra.map (jointRow T)),show ExteriorAlgebra.map (jointRow T) (ι _ v) = ι _ (jointRow T v)
      from ExteriorAlgebra.map_apply_ι _ _,mul_assoc,contractLeft_ι_mul,ha,contractLeft_ι_mul,
      map_sub,map_smul (ExteriorAlgebra.map (jointRow T)),map_mul (ExteriorAlgebra.map (jointRow T)),sub_mul,smul_mul_assoc,mul_assoc]
    rw [show ExteriorAlgebra.map (jointRow T) (ι _ v) = ι _ (jointRow T v)
      from ExteriorAlgebra.map_apply_ι _ _]
    rfl

end XuGap.Su2Construction.Block
end
