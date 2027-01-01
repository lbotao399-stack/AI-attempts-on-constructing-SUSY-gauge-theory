import B7ActualOldPhysicalColorGaugeDet432
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Same actual physical color gauge is spin-independent, exact
commutation with all literal liftSpin matrices (including chi/charge). -/
noncomputable section
namespace B7ActualOldPhysicalColorGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Kronecker

def siteSlotReindex (n:ℕ):(Fin 4×Fin 3)×Site n≃Slot n where
  toFun i:=(i.2,i.1.1,i.1.2)
  invFun i:=((i.2.1,i.2.2),i.1)
  left_inv i:=by rcases i with ⟨⟨s,a⟩,x⟩;rfl
  right_inv i:=by rcases i with ⟨x,s,a⟩;rfl

theorem groupMatrix_siteBlock (n:ℕ)(g:Site n→SU2):
    groupMatrix n 4 g=Matrix.reindex (siteSlotReindex n) (siteSlotReindex n)
      (Matrix.blockDiagonal (fun x=>(1:Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ adMatrix (g x))):=by
  ext i j
  simp [groupMatrix_apply,Matrix.reindex_apply,Matrix.blockDiagonal_apply,siteSlotReindex,
    Matrix.kronecker,Matrix.kroneckerMap,Matrix.one_apply] <;> split_ifs <;> simp_all

theorem liftSpin_siteBlock (n:ℕ)(M:Matrix (Fin 4) (Fin 4) ℂ):
    liftSpin (n:=n) M=Matrix.reindex (siteSlotReindex n) (siteSlotReindex n)
      (Matrix.blockDiagonal (fun _ :Site n=>M⊗ₖ(1:Matrix (Fin 3) (Fin 3) ℂ))):=by
  ext i j
  simp [liftSpin,Matrix.reindex_apply,Matrix.blockDiagonal_apply,siteSlotReindex,
    Matrix.kronecker,Matrix.kroneckerMap,Matrix.one_apply] <;> split_ifs <;> simp_all

theorem actual_groupMatrix_liftSpin_comm (n:ℕ)(g:Site n→SU2)(M:Matrix (Fin 4) (Fin 4) ℂ):
    groupMatrix n 4 g*liftSpin M=liftSpin M*groupMatrix n 4 g:=by
  rw [groupMatrix_siteBlock,liftSpin_siteBlock]
  let e:=siteSlotReindex n
  let G:=fun x:Site n=>(1:Matrix (Fin 4) (Fin 4) ℂ)⊗ₖ adMatrix (g x)
  let S:=fun _ :Site n=>M⊗ₖ(1:Matrix (Fin 3) (Fin 3) ℂ)
  change Matrix.reindexAlgEquiv ℂ ℂ e (Matrix.blockDiagonal G)*
    Matrix.reindexAlgEquiv ℂ ℂ e (Matrix.blockDiagonal S)=
    Matrix.reindexAlgEquiv ℂ ℂ e (Matrix.blockDiagonal S)*
      Matrix.reindexAlgEquiv ℂ ℂ e (Matrix.blockDiagonal G)
  rw [←map_mul,←map_mul,←Matrix.blockDiagonal_mul,←Matrix.blockDiagonal_mul]
  congr 1
  funext x
  simp [G,S,←Matrix.mul_kronecker_mul]

end B7ActualOldPhysicalColorGauge
#print axioms B7ActualOldPhysicalColorGauge.actual_groupMatrix_liftSpin_comm
