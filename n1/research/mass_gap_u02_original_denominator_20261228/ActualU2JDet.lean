import XuGap.ActualU2SpinReality
import Mathlib.Data.Matrix.Kronecker
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
namespace XuGap.ActualU2JDet
noncomputable section
open scoped Matrix Kronecker BigOperators
open ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01 ActualU2SpinReality
variable {n:ℕ} [NeZero n]

theorem spinJ_det : spinJ.det=1 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;-1,0]
  let T := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M
  have he : spinJ = Matrix.reindex finProdFinEquiv finProdFinEquiv T := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [spinJ,T,M,Matrix.reindex_apply,Matrix.submatrix_apply,
      Matrix.kronecker,Matrix.kroneckerMap,Matrix.one_apply,finProdFinEquiv] <;> rfl
  rw [he,Matrix.det_reindex_self,Matrix.det_kronecker]
  simp [M,Matrix.det_fin_two_of]

theorem liftSpin_kronecker (M:SpinM) : liftSpin (n:=n) M =
    (1:Matrix (Site n) (Site n) ℂ) ⊗ₖ (M ⊗ₖ (1:ColorM)) := by
  ext i j
  by_cases h1:i.1=j.1 <;> by_cases h2:i.2.2=j.2.2 <;>
    simp [liftSpin,Matrix.kronecker,Matrix.kroneckerMap,Matrix.one_apply,h1,h2]

theorem J_det : (J (n:=n)).det=1 := by
  unfold J
  rw [liftSpin_kronecker,Matrix.det_kronecker,Matrix.det_kronecker,spinJ_det]
  simp

theorem ordered_J_det : (orderedMatrix (J (n:=n))).det=1 := by
  change (Matrix.reindex (slotOrder n) (slotOrder n) J).det=1
  rw [Matrix.det_reindex_self,J_det]

theorem J_real : (J (n:=n)).map star=J := by
  ext i j
  rcases i with ⟨x,a,c⟩
  rcases j with ⟨y,b,d⟩
  unfold J liftSpin
  simp only [Matrix.map_apply]
  split
  · fin_cases a <;> fin_cases b <;> simp [spinJ]
  · simp

theorem chir_real : (chir (n:=n)).map star=chir := by
  ext i j
  rcases i with ⟨x,a,c⟩
  rcases j with ⟨y,b,d⟩
  unfold chir liftSpin
  simp only [Matrix.map_apply]
  split
  · fin_cases a <;> fin_cases b <;> simp [gradingSpin]
  · simp

#print axioms spinJ_det
#print axioms liftSpin_kronecker
#print axioms J_det
#print axioms ordered_J_det
#print axioms J_real
#print axioms chir_real
end
end XuGap.ActualU2JDet
