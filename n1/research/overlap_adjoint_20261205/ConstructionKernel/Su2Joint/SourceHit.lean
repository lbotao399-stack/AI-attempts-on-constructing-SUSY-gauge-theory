import Su2Joint.Sources

/-! A left derivative inserts precisely its physical row. All even factors may be retained, including the differentiated one. -/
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
variable {I J : Type} [DecidableEq J]

theorem hit_product (d : Module.Dual ℂ (Test I)) (p q : Bra I) :
    contractLeft d (p * q) = contractLeft d p * q + involute p * contractLeft d q := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap z =>
    rw [contractLeft_algebraMap_mul,contractLeft_algebraMap,zero_mul,zero_add,AlgHom.commutes]
  | add a b ha hb =>
    rw [add_mul,map_add,ha,hb,map_add,map_add,add_mul,add_mul]
    abel
  | ι_mul a u ha =>
    rw [mul_assoc,contractLeft_ι_mul,ha,contractLeft_ι_mul,map_mul,involute_ι,sub_mul,
      smul_mul_assoc,mul_add,neg_mul,neg_mul,mul_assoc,mul_assoc]
    abel

theorem generated_hit (f : J → Test I) (L : List J) (h : L.Nodup) (i : J) :
    contractLeft (LinearMap.proj (Sum.inr i)) (generate f L) =
      if i ∈ L then gen (physicalRows I J (f i)) * generate f L else 0 := by
  induction L with
  | nil => simp [generate,contractLeft_one]
  | cons j L ih =>
    rw [List.nodup_cons] at h
    rw [generate_cons,hit_product,factor_hit,even_factor,ih h.2]
    by_cases hij : i = j
    · subst i
      rw [if_pos rfl,if_neg h.1,if_pos List.mem_cons_self,mul_zero,add_zero,
        ← mul_assoc,factor_repeat]
    rw [if_neg hij,zero_mul,zero_add]
    by_cases hi : i ∈ L
    · rw [if_pos hi,if_pos (List.mem_cons_of_mem _ hi),← mul_assoc,
        generator_slide _ (even_factor f j),mul_assoc]
    rw [if_neg hi,if_neg (by simp [hij,hi]),mul_zero]

omit [DecidableEq J] in
theorem physical_delete (i : J) (p : Bra I) :
    contractLeft (LinearMap.proj (Sum.inr i)) (ExteriorAlgebra.map (physicalRows I J) p) = 0 := by
  rw [delete_linear,show (LinearMap.proj (Sum.inr i)).comp (physicalRows I J) =
    (0 : Module.Dual ℂ (Test I)) from rfl,map_zero,LinearMap.zero_apply,map_zero]

def supplied (f : J → Test I) (L : List J) (p : Bra I) :=
  generate f L * ExteriorAlgebra.map (physicalRows I J) p

theorem supplied_hit (f : J → Test I) (L : List J) (h : L.Nodup) (p : Bra I)
    {i : J} (hi : i ∈ L) :
    contractLeft (LinearMap.proj (Sum.inr i)) (supplied f L p) = supplied f L (gen (f i) * p) := by
  rw [supplied,hit_product,physical_delete,mul_zero,add_zero,generated_hit _ _ h,
    if_pos hi,supplied,map_mul (ExteriorAlgebra.map (physicalRows I J)),
    show ExteriorAlgebra.map (physicalRows I J) (gen (f i)) = gen (physicalRows I J (f i))
      from ExteriorAlgebra.map_apply_ι _ _,← generator_slide _ (even_generate f L),mul_assoc]

end XuGap.Su2Construction.Joint
end
