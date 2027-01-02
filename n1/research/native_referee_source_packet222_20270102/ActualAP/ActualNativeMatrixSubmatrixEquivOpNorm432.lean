import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
theorem actualNativeMatrixSubmatrixEquivOpNormLe432{I J:Type}[Fintype I][Fintype J][DecidableEq I][DecidableEq J]
    (e:I≃J)(A:Matrix J J ℂ):‖A.submatrix e e‖≤‖A‖:=by
  rw [←Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro x
  let y:EuclideanSpace ℂ J:=WithLp.toLp 2 (fun j=>x (e.symm j))
  have hxy:‖y‖=‖x‖:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    exact e.symm.sum_comp (fun i=>‖x i‖^2)
  let B:=A.submatrix e e
  have hread(i:I):(Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ) B x) i=(Matrix.toEuclideanCLM (n:=J) (𝕜:=ℂ) A y) (e i):=by
    change (∑k:I,A (e i) (e k)*x k)=(∑j:J,A (e i) j*y j)
    simpa [y] using e.sum_comp (fun j:J=>A (e i) j*y j)
  have hnorm:‖Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ) B x‖=‖Matrix.toEuclideanCLM (n:=J) (𝕜:=ℂ) A y‖:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp only [hread]
    exact e.sum_comp (fun j:J=>‖(Matrix.toEuclideanCLM (n:=J) (𝕜:=ℂ) A y) j‖^2)
  change ‖Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ) B x‖≤‖A‖*‖x‖
  rw [hnorm,←hxy]
  exact (Matrix.toEuclideanCLM (n:=J) (𝕜:=ℂ) A).le_opNorm y
theorem actualNativeMatrixSubmatrixEquivOpNorm432{I J:Type}[Fintype I][Fintype J][DecidableEq I][DecidableEq J]
    (e:I≃J)(A:Matrix J J ℂ):‖A.submatrix e e‖=‖A‖:=by
  refine le_antisymm (actualNativeMatrixSubmatrixEquivOpNormLe432 e A) ?_
  have h:=actualNativeMatrixSubmatrixEquivOpNormLe432 e.symm (A.submatrix e e)
  have hh:(A.submatrix e e).submatrix e.symm e.symm=A:=by
    ext i j;simp [Matrix.submatrix]
  simpa only [hh] using h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeMatrixSubmatrixEquivOpNorm432
