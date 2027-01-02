import Su2Joint.Reference

/-! The bilinear interchange formula before gauge integration. Normal ordering cancels internal contractions and leaves only contractions across the two polynomials. -/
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

theorem normal_product (u : Test (Slot n)) (p q : Bra (Slot n)) :
    reference n (wick n (1/2) (gen u * p) * q) =
      (1/2:ℂ) * reference n
        (wick n (1/2) (involute p) * contractLeft (contactForm n u) q) := by
  rw [wick_left,sub_mul,smul_mul_assoc,mul_assoc,map_sub,map_smul,smul_eq_mul,
    reference_step,delete_product,map_add,wick_parity]
  ring

theorem blade_grade {k : ℕ} (f : Fin k → Test (Slot n)) :
    involute (blade f) = ((-1:ℂ)^k) • blade f := by
  induction k with
  | zero => rw [blade_nil,map_one,pow_zero,one_smul]
  | succ k ih =>
    rw [blade_head,map_mul,ih,show involute (gen (f 0)) = -gen (f 0) from involute_ι _,
      neg_mul,mul_smul_comm,pow_succ,mul_neg_one,neg_smul]

theorem grade_map (T : Test (Slot n) →ₗ[ℂ] Test (Slot l)) (p : Bra (Slot n)) :
    involute (ExteriorAlgebra.map T p) = ExteriorAlgebra.map T (involute p) := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap z => rw [AlgHom.commutes,AlgHom.commutes,AlgHom.commutes,AlgHom.commutes]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | ι_mul a u ha =>
    rw [map_mul,map_mul,map_mul,map_mul,ha,involute_ι,map_neg,
      show ExteriorAlgebra.map T (ι _ u) = ι _ (T u) from ExteriorAlgebra.map_apply_ι _ _,involute_ι]

variable (U : Config (n*3))

theorem transfer_blade {k : ℕ} (f : Fin k → Test (Slot n)) (q : Bra (Slot (n*3))) :
    reference (n*3) (wick (n*3) (1/2) (ExteriorAlgebra.map (mean U).vecMulLinear (blade f)) * q) =
      reference n (wick n (1/2) (blade f) * conditional U q) := by
  induction k generalizing q with
  | zero =>
    rw [blade_nil,map_one,wick_one,wick_one,one_mul,one_mul,reverse_stationary]
  | succ k ih =>
    rw [blade_head,map_mul (ExteriorAlgebra.map (mean U).vecMulLinear),
      show ExteriorAlgebra.map (mean U).vecMulLinear (gen (f 0)) = gen (f 0 ᵥ* mean U)
        from ExteriorAlgebra.map_apply_ι _ _,normal_product,normal_product,conditional_delete,
      grade_map,blade_grade]
    have hm (z : ℂ) (p : Bra (Slot n)) :
        ExteriorAlgebra.map (mean U).vecMulLinear (z • p) =
          z • ExteriorAlgebra.map (mean U).vecMulLinear p :=
      (ExteriorAlgebra.map (mean U).vecMulLinear).toLinearMap.map_smul z p
    rw [hm]
    simp only [map_smul,smul_mul_assoc,ih]

theorem transfer (p : Bra (Slot n)) (q : Bra (Slot (n*3))) :
    reference (n*3) (pull (mean U) (1/3) p * q) = reference n (p * conditional U q) := by
  obtain ⟨p,rfl⟩ := (wick n (1/2)).surjective p
  refine blade_span p (fun x =>
    reference (n*3) (pull (mean U) (1/3) (wick n (1/2) x) * q) =
      reference n (wick n (1/2) x * conditional U q)) ?_ ?_ ?_
  · intro k f
    rw [forward_chart]
    exact transfer_blade U f q
  · intro z a ha
    rw [map_smul,map_smul,smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,ha]
  intro a b ha hb
  rw [map_add,map_add,add_mul,add_mul,map_add,map_add,ha,hb]

end XuGap.Su2Construction.Joint
end
