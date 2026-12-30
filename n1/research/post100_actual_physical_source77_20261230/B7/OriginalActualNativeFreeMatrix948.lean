import OriginalActualFreeDFTKernel948
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
open scoped Matrix BigOperators
namespace XuGap.OriginalActualNativeFreeMatrix948
open ActualFiniteSU2OverlapU01 OriginalActualFreeSpinBand948 OriginalActualFreeDFT948
noncomputable section
variable (n:ℕ) [NeZero n]

abbrev SpinColor := Fin 4→Fin 3→ℂ
abbrev MeshFields := Mesh n→Mesh n→Mesh n→Mesh n→SpinColor

/-- Actual native slot (site,spin,adjoint color) converted to the
canonical four cyclic axes with the same spin/color labels. -/
def nativeMesh : (Slot n→ℂ) ≃ₗ[ℂ] MeshFields n where
  toFun f x y z w a c :=
    f (((ZMod.finEquiv n).symm x,(ZMod.finEquiv n).symm y,
      (ZMod.finEquiv n).symm z,(ZMod.finEquiv n).symm w),a,c)
  invFun f i :=
    f (ZMod.finEquiv n i.1.1) (ZMod.finEquiv n i.1.2.1)
      (ZMod.finEquiv n i.1.2.2.1) (ZMod.finEquiv n i.1.2.2.2) i.2.1 i.2.2
  left_inv f := by funext i; rcases i with ⟨⟨x,y,z,w⟩,a,c⟩; simp
  right_inv f := by funext x y z w a c; simp
  map_add' f g := rfl
  map_smul' c f := rfl

def meshDFT : MeshFields n ≃ₗ[ℂ] MeshFields n :=
  (LinearEquiv.piCongrRight (fun _=>LinearEquiv.piCongrRight (fun _=>dft2 n SpinColor))).trans
    (dft2 n (Mesh n→Mesh n→SpinColor))

def meshTwist (b:Fin 4→Bool) : MeshFields n ≃ₗ[ℂ] MeshFields n where
  toFun f x y z w := shiftPhase n b x y z w • f x y z w
  invFun f x y z w := (shiftPhase n b x y z w)⁻¹ • f x y z w
  left_inv f := by
    funext x y z w
    simp [smul_smul,shiftPhase,Complex.exp_ne_zero]
  right_inv f := by
    funext x y z w
    simp [smul_smul,shiftPhase,Complex.exp_ne_zero]
  map_add' f g := by funext x y z w; exact smul_add _ _ _
  map_smul' c f := by
    funext x y z w
    change shiftPhase n b x y z w • (c • f x y z w) = c • (shiftPhase n b x y z w • f x y z w)
    exact smul_comm (shiftPhase n b x y z w) c (f x y z w)

def nativeAPDFT (b:Fin 4→Bool) : (Slot n→ℂ) ≃ₗ[ℂ] MeshFields n :=
  (nativeMesh n).trans ((meshTwist n b).trans (meshDFT n))

/-- Exact original spin symbol tensored identity on three native
adjoint color slots. -/
def nativeSymbol (v:Mesh n→Mesh n→Mesh n→Mesh n→Fin 4→ℝ) :
    MeshFields n→ₗ[ℂ] MeshFields n where
  toFun f x y z w a c := (freeSpinW (v x y z w) *ᵥ fun j=> f x y z w j c) a
  map_add' f g := by
    funext x y z w a c
    change (freeSpinW (v x y z w) *ᵥ (fun j=>f x y z w j c+g x y z w j c)) a = _
    rw [show (fun j=>f x y z w j c+g x y z w j c) =
      (fun j=>f x y z w j c)+(fun j=>g x y z w j c) by rfl,Matrix.mulVec_add]
    rfl
  map_smul' c f := by
    funext x y z w a d
    change (freeSpinW (v x y z w) *ᵥ (c • (fun j=>f x y z w j d))) a = _
    rw [Matrix.mulVec_smul]
    rfl

theorem nativeSymbol_sq (v:Mesh n→Mesh n→Mesh n→Mesh n→Fin 4→ℝ)
    (f:MeshFields n) : nativeSymbol n v (nativeSymbol n v f)=f := by
  funext x y z w a c
  change (freeSpinW (v x y z w) *ᵥ (freeSpinW (v x y z w) *ᵥ (fun j=>f x y z w j c))) a = _
  rw [Matrix.mulVec_mulVec,freeSpin_involution,Matrix.one_mulVec]

def nativeFreeAction (b:Fin 4→Bool) (v:Mesh n→Mesh n→Mesh n→Mesh n→Fin 4→ℝ) :
    (Slot n→ℂ)→ₗ[ℂ](Slot n→ℂ) :=
  (nativeAPDFT n b).symm.toLinearMap.comp ((nativeSymbol n v).comp (nativeAPDFT n b).toLinearMap)

theorem nativeFreeAction_sq (b:Fin 4→Bool) (v:Mesh n→Mesh n→Mesh n→Mesh n→Fin 4→ℝ) :
    (nativeFreeAction n b v).comp (nativeFreeAction n b v)=LinearMap.id := by
  ext f
  simp [nativeFreeAction,nativeSymbol_sq]

/-- The actual numerical finite free matrix, in original native slots.
No arbitrary involution is supplied: it is constructed by actual AP
Fourier inversion and the complete sampled spin graph vector. -/
def nativeFreeMatrix (b:Fin 4→Bool) (v:Mesh n→Mesh n→Mesh n→Mesh n→Fin 4→ℝ) : Op n :=
  LinearMap.toMatrix' (nativeFreeAction n b v)

theorem nativeFreeMatrix_sq (b:Fin 4→Bool) (v:Mesh n→Mesh n→Mesh n→Mesh n→Fin 4→ℝ) :
    nativeFreeMatrix n b v*nativeFreeMatrix n b v=1 := by
  unfold nativeFreeMatrix
  rw [←LinearMap.toMatrix'_comp,nativeFreeAction_sq,LinearMap.toMatrix'_id]

end
end XuGap.OriginalActualNativeFreeMatrix948
#print axioms XuGap.OriginalActualNativeFreeMatrix948.nativeMesh
#print axioms XuGap.OriginalActualNativeFreeMatrix948.nativeSymbol_sq
#print axioms XuGap.OriginalActualNativeFreeMatrix948.nativeFreeAction_sq
#print axioms XuGap.OriginalActualNativeFreeMatrix948.nativeFreeMatrix_sq
