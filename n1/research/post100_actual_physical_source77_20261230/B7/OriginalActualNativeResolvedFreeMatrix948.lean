import OriginalActualNativeFreeMatrix948
set_option maxRecDepth 8000
set_option maxHeartbeats 500000
open scoped Matrix BigOperators
namespace XuGap.OriginalActualNativeFreeMatrix948
open ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01 OriginalActualFreeSpinBand948 OriginalActualFreeDFT948
noncomputable section
variable (n:ℕ) [NeZero n]

/-- Actual primary removable pole at zero is −Γ, NOT a finite v
substitution. The resolved symbol agrees with the original at every
real nonpole sample. -/
def resolvedSpinW (v:Option (Fin 4→ℝ)) : SpinMat :=
  match v with
  | none => -gradingSpin
  | some a => freeSpinW a

theorem resolvedSpinW_sq (v:Option (Fin 4→ℝ)) :
    resolvedSpinW v*resolvedSpinW v=1 := by
  cases v with
  | none => simp [resolvedSpinW,grading_sq]
  | some a => exact freeSpin_involution a

theorem resolvedSpinW_star (v:Option (Fin 4→ℝ)) : star (resolvedSpinW v)=resolvedSpinW v := by
  cases v with
  | none => simp [resolvedSpinW,grading_star]
  | some a => exact freeSpin_hermitian a

def resolvedSymbol (v:Mesh n→Mesh n→Mesh n→Mesh n→Option (Fin 4→ℝ)) :
    MeshFields n→ₗ[ℂ] MeshFields n where
  toFun f x y z w a c := (resolvedSpinW (v x y z w) *ᵥ fun j=> f x y z w j c) a
  map_add' f g := by
    funext x y z w a c
    change (resolvedSpinW (v x y z w) *ᵥ (fun j=>f x y z w j c+g x y z w j c)) a = _
    rw [show (fun j=>f x y z w j c+g x y z w j c) =
      (fun j=>f x y z w j c)+(fun j=>g x y z w j c) by rfl,Matrix.mulVec_add]
    rfl
  map_smul' c f := by
    funext x y z w a d
    change (resolvedSpinW (v x y z w) *ᵥ (c • (fun j=>f x y z w j d))) a = _
    rw [Matrix.mulVec_smul]
    rfl

theorem resolvedSymbol_sq (v:Mesh n→Mesh n→Mesh n→Mesh n→Option (Fin 4→ℝ))
    (f:MeshFields n) : resolvedSymbol n v (resolvedSymbol n v f)=f := by
  funext x y z w a c
  change (resolvedSpinW (v x y z w) *ᵥ (resolvedSpinW (v x y z w) *ᵥ (fun j=>f x y z w j c))) a = _
  rw [Matrix.mulVec_mulVec,resolvedSpinW_sq,Matrix.one_mulVec]

def resolvedAction (b:Fin 4→Bool) (v:Mesh n→Mesh n→Mesh n→Mesh n→Option (Fin 4→ℝ)) :
    (Slot n→ℂ)→ₗ[ℂ](Slot n→ℂ) :=
  (nativeAPDFT n b).symm.toLinearMap.comp ((resolvedSymbol n v).comp (nativeAPDFT n b).toLinearMap)

theorem resolvedAction_sq (b:Fin 4→Bool) (v:Mesh n→Mesh n→Mesh n→Mesh n→Option (Fin 4→ℝ)) :
    (resolvedAction n b v).comp (resolvedAction n b v)=LinearMap.id := by
  ext f
  simp [resolvedAction,resolvedSymbol_sq]

def resolvedMatrix (b:Fin 4→Bool) (v:Mesh n→Mesh n→Mesh n→Mesh n→Option (Fin 4→ℝ)) : Op n :=
  LinearMap.toMatrix' (resolvedAction n b v)

/-- Includes the actual removable symbol in the periodic source. -/
theorem resolvedMatrix_sq (b:Fin 4→Bool) (v:Mesh n→Mesh n→Mesh n→Mesh n→Option (Fin 4→ℝ)) :
    resolvedMatrix n b v*resolvedMatrix n b v=1 := by
  unfold resolvedMatrix
  rw [←LinearMap.toMatrix'_comp,resolvedAction_sq,LinearMap.toMatrix'_id]

end
end XuGap.OriginalActualNativeFreeMatrix948
#print axioms XuGap.OriginalActualNativeFreeMatrix948.resolvedSpinW_sq
#print axioms XuGap.OriginalActualNativeFreeMatrix948.resolvedSpinW_star
#print axioms XuGap.OriginalActualNativeFreeMatrix948.resolvedMatrix_sq
