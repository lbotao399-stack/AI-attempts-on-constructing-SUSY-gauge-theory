import ActualPortHeatPairProjectionForm432
/-! Exact finite rank-two orthonormal projector action on the actual
paired Euclidean columns; its cross terms vanish only under genuine
orthogonality. -/
namespace Paper
open YM YM.CF Matrix Finset
noncomputable section
set_option maxHeartbeats 700000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortHeatPairProjectionAction432(u v x:n→ℂ):
    actualPortHeatPairProjection432 u v *ᵥ x=
      dotProduct (fun i=>star (u i)) x • u+
        dotProduct (fun i=>star (v i)) x • v:=by
  ext i
  simp only [Matrix.mulVec,dotProduct,actualPortHeatPairProjection432,add_mul,
    Finset.sum_add_distrib,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_mul,Finset.sum_mul]
  apply congrArg₂ (·+·) <;> apply Finset.sum_congr rfl <;> intro j hj <;> ring

theorem actualPortHeatPairProjectionUnit432(u v:n→ℂ)
    (hu:dotProduct (fun i=>star (u i)) u=1)
    (hv:dotProduct (fun i=>star (v i)) v=1)
    (hUV:dotProduct (fun i=>star (u i)) v=0)
    (hVU:dotProduct (fun i=>star (v i)) u=0):
    actualPortHeatPairProjection432 u v *ᵥ u=u∧
      actualPortHeatPairProjection432 u v *ᵥ v=v:=by
  constructor
  · rw [actualPortHeatPairProjectionAction432,hu,hVU,one_smul,zero_smul,add_zero]
  · rw [actualPortHeatPairProjectionAction432,hUV,hv,one_smul,zero_smul,zero_add]

theorem actualPortHeatPairProjectionZero432(u v x:n→ℂ)
    (hu:dotProduct (fun i=>star (u i)) x=0)
    (hv:dotProduct (fun i=>star (v i)) x=0):
    actualPortHeatPairProjection432 u v *ᵥ x=0:=by
  rw [actualPortHeatPairProjectionAction432,hu,hv,zero_smul,zero_smul,add_zero]
end
end Paper
#print axioms Paper.actualPortHeatPairProjectionAction432
#print axioms Paper.actualPortHeatPairProjectionUnit432
#print axioms Paper.actualPortHeatPairProjectionZero432
