import Su2Block.ShiftDelete

/-! Perform the translation inside a single exterior algebra and then integrate out precisely the centered variables. This retains all signs, including odd spectators. -/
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

variable {m : ℕ} (M : Matrix (Slot n) (Slot m) ℂ) (c : ℂ)
  (p : Bra (Slot n)) (q : Bra (Slot m))

theorem shift_unwick :
    integrateNoise n m c (ExteriorAlgebra.map (jointRow M.vecMulLinear) (wick n c p) *
      ExteriorAlgebra.map (includeFine n m) q) = ExteriorAlgebra.map M.vecMulLinear p * q := by
  let T := jointRow M.vecMulLinear
  let B := ExteriorAlgebra.map T
  let Y := ExteriorAlgebra.map (includeFine n m) q
  let D := ExteriorAlgebra.map M.vecMulLinear
  change integrateNoise n m c (B (wick n c p) * Y) = D p * q
  induction p using CliffordAlgebra.left_induction with
  | algebraMap z =>
    rw [Algebra.algebraMap_eq_smul_one,map_smul,wick_one,map_smul B,map_one,smul_mul_assoc,
      one_mul,map_smul,map_smul D,map_one,smul_mul_assoc,one_mul]
    exact congrArg (z • ·) (fine_integral n c q)
  | add a b ha hb =>
    rw [map_add,map_add,add_mul,map_add,ha,hb,map_add,add_mul]
  | ι_mul a u ha =>
    change integrateNoise n m c (B (wick n c (gen u * a)) * Y) = D (gen u * a) * q
    rw [wick_left,map_sub B,map_mul B,map_smul B,sub_mul,smul_mul_assoc,mul_assoc,
      map_sub,map_smul,show B (gen u) = ι _ (T u) from ExteriorAlgebra.map_apply_ι _ _,
      integrate_step,ha]
    have he := shifted_delete M.vecMulLinear u (wick n c a) q
    change contractLeft (noise n m (T u)) (B (wick n c a) * Y) =
      B (contractLeft (contactForm n u) (wick n c a)) * Y at he
    rw [he,add_sub_cancel_right,map_mul D,mul_assoc,
      show D (gen u) = gen (T u).2 from ExteriorAlgebra.map_apply_ι M.vecMulLinear u]

theorem translation :
    integrateNoise n m c (ExteriorAlgebra.map (jointRow M.vecMulLinear) p *
      ExteriorAlgebra.map (includeFine n m) q) = pull M c p * q := by
  have h := shift_unwick M c (wick n (-c) p) q
  have hc := wick_cancel (-c) p
  rw [neg_neg] at hc
  rw [hc] at h
  exact h

end XuGap.Su2Construction.Block
end
