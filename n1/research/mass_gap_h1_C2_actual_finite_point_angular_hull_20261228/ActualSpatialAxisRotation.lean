import XuGap.RestSpace
import XuGap.MomentumMesh
import XuGap.LorentzSupport
noncomputable section
open scoped InnerProductSpace
namespace XuGap
theorem actualJointVector_split (x:Momentum):jointVector (splitPosition x)=x:=by
  ext i;cases i using Fin.cases <;> rfl
theorem actualSplit_jointVector (p:FourMomentum):splitPosition (jointVector p)=p:=by rfl
theorem actualJointVector_norm_sq (p:FourMomentum):‖jointVector p‖^2=‖p.1‖^2+‖p.2‖^2:=by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ,PiLp.norm_sq_eq_of_L2]
  rfl
def actualSpatialAxes (R:Spatial≃ₗᵢ[ℝ]Spatial):Momentum≃ₗᵢ[ℝ]Momentum where
  toLinearEquiv:=
    { toFun:=fun x=>jointVector (spatialTurn R (splitPosition x))
      invFun:=fun x=>jointVector (spatialTurn R.symm (splitPosition x))
      left_inv:=by
        intro x
        dsimp only
        rw [actualSplit_jointVector]
        simp only [spatialTurn,LinearIsometryEquiv.symm_apply_apply,Prod.mk.eta,actualJointVector_split]
      right_inv:=by
        intro x
        dsimp only
        rw [actualSplit_jointVector]
        simp only [spatialTurn,LinearIsometryEquiv.apply_symm_apply,Prod.mk.eta,actualJointVector_split]
      map_add':=by
        intro x y
        rw [←map_add]
        congr 1
        apply Prod.ext
        · rfl
        · change R ((splitPosition (x+y)).2)=R ((splitPosition x).2)+R ((splitPosition y).2)
          rw [←map_add];congr 1
      map_smul':=by
        intro c x
        rw [←map_smul]
        congr 1
        apply Prod.ext
        · rfl
        · change R ((splitPosition (c • x)).2)=c • R ((splitPosition x).2)
          rw [←map_smul];congr 1 }
  norm_map':=by
    intro x
    change ‖jointVector (spatialTurn R (splitPosition x))‖=‖x‖
    have h:‖jointVector (spatialTurn R (splitPosition x))‖^2=‖x‖^2:=by
      rw [actualJointVector_norm_sq,show ‖(spatialTurn R (splitPosition x)).2‖=‖(splitPosition x).2‖ from R.norm_map _]
      change ‖(splitPosition x).1‖^2+‖(splitPosition x).2‖^2=_
      rw [←actualJointVector_norm_sq,actualJointVector_split]
    exact le_antisymm (le_of_sq_le_sq h.le (norm_nonneg _)) (le_of_sq_le_sq h.ge (norm_nonneg _))
theorem actualSpatialAxes_time (R:Spatial≃ₗᵢ[ℝ]Spatial) (x:Momentum):
    actualSpatialAxes R x 0=x 0:=rfl
theorem actualSpatialAxes_joint (R:Spatial≃ₗᵢ[ℝ]Spatial) (p:FourMomentum):
    actualSpatialAxes R (jointVector p)=jointVector (spatialTurn R p):=rfl
#print axioms XuGap.actualJointVector_split
#print axioms XuGap.actualSplit_jointVector
#print axioms XuGap.actualJointVector_norm_sq
#print axioms XuGap.actualSpatialAxes
#print axioms XuGap.actualSpatialAxes_time
#print axioms XuGap.actualSpatialAxes_joint
end XuGap
