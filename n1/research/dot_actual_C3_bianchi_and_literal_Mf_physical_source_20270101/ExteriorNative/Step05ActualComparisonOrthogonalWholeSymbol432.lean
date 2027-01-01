import Step05ActualTaggedComparisonCenterProvenance432

/-! Orthogonal supports of the literal actual comparison half-CAR:
whole symbol multiplicative ONLY across genuinely disjoint modes. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open CliffordAlgebra
variable {V:Type*} [AddCommGroup V] [Module ℂ V]
local notation "Ext" => ExteriorAlgebra ℂ V

 theorem actualComparisonContractMulOfZero432
    (d : Module.Dual ℂ V) (x y : Ext)
    (hy : contractLeft (Q:=(0:QuadraticForm ℂ V)) d y=0) :
    contractLeft (Q:=(0:QuadraticForm ℂ V)) d (x*y)=
      contractLeft (Q:=(0:QuadraticForm ℂ V)) d x*y := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap =>
    rw [contractLeft_algebraMap_mul,hy,mul_zero,contractLeft_algebraMap,zero_mul]
  | add x z hx hz => simp [add_mul,map_add,hx,hz]
  | ι_mul v x hx =>
    rw [mul_assoc,contractLeft_ι_mul,hx,contractLeft_ι_mul,sub_mul,smul_mul_assoc,mul_assoc]

theorem actualComparisonContractSymbolOfOrthogonal432
    (Q : QuadraticForm ℂ V) (B : LinearMap.BilinForm ℂ V)
    (hB : B.toQuadraticMap=(0:QuadraticForm ℂ V)-Q)
    (d : Module.Dual ℂ V) (l : List V)
    (hd : ∀ v∈l,d v=0) :
    contractLeft (Q:=(0:QuadraticForm ℂ V)) d
      (changeForm hB (actualComparisonCliffordVectorWord432 Q l))=0 := by
  induction l with
  | nil => simp [actualComparisonCliffordVectorWord432]
  | cons v l ih =>
    change contractLeft (Q:=(0:QuadraticForm ℂ V)) d
      (changeForm hB (CliffordAlgebra.ι Q v *
        actualComparisonCliffordVectorWord432 Q l))=0
    rw [changeForm_ι_mul,map_sub,contractLeft_ι_mul,hd v (by simp),
      ih (fun w hw=>hd w (by simp [hw])),zero_smul,mul_zero,sub_zero]
    rw [contractLeft_comm,ih (fun w hw=>hd w (by simp [hw])),map_zero,neg_zero,sub_zero]

theorem actualComparisonWholeSymbolOrthogonalAppend432
    (Q : QuadraticForm ℂ V) (B : LinearMap.BilinForm ℂ V)
    (hB : B.toQuadraticMap=(0:QuadraticForm ℂ V)-Q)
    (l r : List V) (h : ∀ v∈l,∀ w∈r,B v w=0) :
    changeForm hB (actualComparisonCliffordVectorWord432 Q (l++r)) =
      changeForm hB (actualComparisonCliffordVectorWord432 Q l) *
        changeForm hB (actualComparisonCliffordVectorWord432 Q r) := by
  induction l with
  | nil => simp [actualComparisonCliffordVectorWord432]
  | cons v l ih =>
    change changeForm hB (CliffordAlgebra.ι Q v *
      actualComparisonCliffordVectorWord432 Q (l++r)) =
        changeForm hB (CliffordAlgebra.ι Q v *
          actualComparisonCliffordVectorWord432 Q l) *
        changeForm hB (actualComparisonCliffordVectorWord432 Q r)
    rw [changeForm_ι_mul,ih (fun a ha=>h a (by simp [ha])),changeForm_ι_mul,
      actualComparisonContractMulOfZero432 _ _ _
        (actualComparisonContractSymbolOfOrthogonal432 Q B hB (B v) r (h v (by simp))),
      sub_mul,mul_assoc]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualComparisonContractMulOfZero432
#print axioms Step17Source.Occupied.HardTwo.actualComparisonContractSymbolOfOrthogonal432
#print axioms Step17Source.Occupied.HardTwo.actualComparisonWholeSymbolOrthogonalAppend432
