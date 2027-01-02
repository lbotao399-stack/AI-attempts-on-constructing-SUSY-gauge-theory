import Su2Block.Translation

/-! Exact coefficientwise identification of the mixed integral with the original centered Berezin integral. This includes an arbitrary spectator in the other factor. -/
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

theorem map_constant (p : Bra (Slot n)) :
    ExteriorAlgebra.map (0 : Test (Slot n) →ₗ[ℂ] Test (Slot m)) p =
      (empty n p) • (1 : Bra (Slot m)) := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap z =>
    rw [AlgHom.commutes,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    simp
  | add a b ha hb => rw [map_add,ha,hb,map_add,add_smul]
  | ι_mul a u _ =>
    rw [map_mul,show ExteriorAlgebra.map (0 : Test (Slot n) →ₗ[ℂ] Test (Slot m)) (ι _ u) = 0
      from (ExteriorAlgebra.map_apply_ι _ _).trans (map_zero _),zero_mul,map_mul,
      show empty n (ι _ u) = 0 from empty_letter _,zero_mul,zero_smul]

theorem noise_berezin [NeZero n] (e : Even n) {s : ℝ} (hs : 0 < s)
    (p : Bra (Slot n)) (q : Bra (Slot m)) :
    integrateNoise n m (s:ℂ)⁻¹
      (ExteriorAlgebra.map (jointRow 0) p * ExteriorAlgebra.map (includeFine n m) q) =
      (((s:ℂ)⁻¹)^(6*n^4) * gaussian n s p) • q := by
  have h : (0 : Matrix (Slot n) (Slot m) ℂ).vecMulLinear = 0 := by
    ext v j
    simp
  have ht := translation (0 : Matrix (Slot n) (Slot m) ℂ) (s:ℂ)⁻¹ p q
  rw [pull_apply,h,map_constant,smul_mul_assoc,one_mul] at ht
  rw [gaussian_wick e hs]
  exact ht

theorem positive_kernel (U : Config (n*3)) (p : Bra (Slot n)) (q : Bra (Slot (n*3))) :
    integrateNoise n (n*3) (1/3)
      (ExteriorAlgebra.map (jointRow (mean U).vecMulLinear) p *
        ExteriorAlgebra.map (includeFine n (n*3)) q) = pull (mean U) (1/3) p * q :=
  translation _ _ _ _

theorem kernel_identity (U : Config (n*3)) (q : Bra (Slot (n*3))) :
    integrateNoise n (n*3) (1/3)
      (ExteriorAlgebra.map (jointRow (mean U).vecMulLinear) 1 *
        ExteriorAlgebra.map (includeFine n (n*3)) q) = q := by
  rw [positive_kernel,pull_unit,one_mul]

end XuGap.Su2Construction.Block
end
