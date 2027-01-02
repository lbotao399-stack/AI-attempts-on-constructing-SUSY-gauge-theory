import Su2Joint.Reverse

/-! Normal ordering at reference covariance one half intertwines both the actual forward kernel and its conditional reverse. -/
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
variable (U : Config (n*3))

theorem conditional_one : conditional U 1 = 1 := gaussian_unit_map _

theorem conditional_rule (u : Test (Slot (n*3))) (p : Bra (Slot (n*3))) :
    conditional U (gen u * p) =
      gen (u ᵥ* (mean U)ᵀ) * conditional U p +
      ((1/2:ℂ) • conditional U (contractLeft (contactForm (n*3) u) p) -
        (1/2:ℂ) • contractLeft (contactForm n (u ᵥ* (mean U)ᵀ)) (conditional U p)) := by
  let d := contactForm n (u ᵥ* (mean U)ᵀ)
  let t := (d.comp (LinearMap.snd ℂ _ _)).comp (reverseRows U)
  have he : (cov (n*3) (Slot n) (reverseRows U u)).comp (reverseRows U) =
      (1/2:ℂ) • contactForm (n*3) u - (1/2:ℂ) • t :=
    LinearMap.ext fun v => reverse_contact U u v
  rw [conditional,gaussian_rule,he,map_sub,map_smul,map_smul,LinearMap.sub_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,map_sub,map_smul,map_smul,gaussian_delete]
  rfl

theorem conditional_chart (p : Bra (Slot (n*3))) :
    conditional U (wick (n*3) (1/2) p) =
      wick n (1/2) (ExteriorAlgebra.map (mean U)ᵀ.vecMulLinear p) := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap z =>
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
      map_smul,wick_one,map_smul,conditional_one,map_smul,wick_one]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | ι_mul a u ha =>
    change conditional U (wick (n*3) (1/2) (gen u * a)) =
      wick n (1/2) (ExteriorAlgebra.map (mean U)ᵀ.vecMulLinear (gen u * a))
    rw [wick_left,map_sub,map_smul,conditional_rule,ha,
      map_mul (ExteriorAlgebra.map (mean U)ᵀ.vecMulLinear),
      show ExteriorAlgebra.map (mean U)ᵀ.vecMulLinear (gen u) = gen (u ᵥ* (mean U)ᵀ)
        from ExteriorAlgebra.map_apply_ι _ _,wick_left]
    abel

theorem forward_chart (p : Bra (Slot n)) :
    pull (mean U) (1/3) (wick n (1/2) p) =
      wick (n*3) (1/2) (ExteriorAlgebra.map (mean U).vecMulLinear p) := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap z =>
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
      map_smul,wick_one,map_smul,pull_unit,map_smul,wick_one]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | ι_mul a u ha =>
    change pull (mean U) (1/3) (wick n (1/2) (gen u * a)) =
      wick (n*3) (1/2) (ExteriorAlgebra.map (mean U).vecMulLinear (gen u * a))
    rw [wick_left,map_sub,map_smul,pull_rule,
      map_mul (ExteriorAlgebra.map (mean U).vecMulLinear),
      show ExteriorAlgebra.map (mean U).vecMulLinear (gen u) = gen (u ᵥ* mean U)
        from ExteriorAlgebra.map_apply_ι _ _,wick_left,← ha,pull_delete _ _ (mean_contact U)]
    module

end XuGap.Su2Construction.Joint
end
