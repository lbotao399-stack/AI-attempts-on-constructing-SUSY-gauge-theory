import Su2Block.Normal

/-! Composition on the entire exterior algebra. The second mean transports the first noise, even with rectangular rows and singular physical weights. -/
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

variable {m : ℕ} (V : Matrix (Slot n) (Slot l) ℂ) (a : ℂ)
  (h : V * (charge (n:=l))⁻¹ * Vᵀ = a • (charge (n:=n))⁻¹)

theorem vec_scale (u : Test (Slot n)) :
    u ᵥ* (a • V) = a • (u ᵥ* V) := by
  funext i
  simp only [Matrix.vecMul,dotProduct,Matrix.smul_apply,Pi.smul_apply,Finset.smul_sum,
    mul_smul_comm]

include h

theorem transport_contact (u v : Test (Slot n)) :
    contactForm l (u ᵥ* V) (v ᵥ* V) = a * contactForm n u v := by
  rw [contact_read,contact_read,← Matrix.mulVec_transpose V v,Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul,Matrix.vecMul_vecMul,← Matrix.mul_assoc,Matrix.mul_neg,Matrix.neg_mul,h,
    ← smul_neg,vec_scale,smul_dotProduct,smul_eq_mul]

theorem transport_delete (u : Test (Slot n)) (p : Bra (Slot n)) :
    contractLeft (contactForm l (u ᵥ* V)) (ExteriorAlgebra.map V.vecMulLinear p) =
      a • ExteriorAlgebra.map V.vecMulLinear (contractLeft (contactForm n u) p) := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap c =>
    rw [contractLeft_algebraMap,map_zero,AlgHom.commutes,contractLeft_algebraMap,smul_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,smul_add]
  | ι_mul x t hx =>
    rw [contractLeft_ι_mul,map_sub,map_smul,map_mul (ExteriorAlgebra.map V.vecMulLinear),map_mul (ExteriorAlgebra.map V.vecMulLinear),
      show ExteriorAlgebra.map V.vecMulLinear (ι _ t) = ι _ (t ᵥ* V)
        from ExteriorAlgebra.map_apply_ι _ _,contractLeft_ι_mul,transport_contact V a h,hx,
      smul_sub,smul_smul,mul_smul_comm]

theorem pull_delete (d : ℂ) (u : Test (Slot n)) (p : Bra (Slot n)) :
    contractLeft (contactForm l (u ᵥ* V)) (pull V d p) =
      a • pull V d (contractLeft (contactForm n u) p) := by
  rw [pull_apply,pull_apply,transport_delete V a h,wick_delete]

theorem compose_pull (M : Matrix (Slot l) (Slot m) ℂ) (c d : ℂ) (p : Bra (Slot n)) :
    pull M c (pull V d p) = pull (V*M) (d+c*a) p := by
  suffices he : (pull M c).comp (pull V d) = pull (V*M) (d+c*a) from
    DFunLike.congr_fun he p
  apply pull_unique
  · rw [LinearMap.comp_apply,pull_unit,pull_unit]
  intro u q
  rw [LinearMap.comp_apply,pull_rule,map_add,map_smul,pull_rule,Matrix.vecMul_vecMul,
    pull_delete V a h,map_smul,smul_smul,add_smul,LinearMap.comp_apply,LinearMap.comp_apply,
    add_assoc,add_comm ((c*a) • _)]

end XuGap.Su2Construction.Block
end
