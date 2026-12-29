import XuGap.ActualStationarySliceCoercivity948
import XuGap.ActualStationaryRealSliceGap948
import XuGap.ActualStationarySliceGeometry948
import XuGap.ActualStationaryHessianRows948
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Actual primary finite Hessian receiver binds the curl, rooted
predictor and metric on one same active tree-slice. Derive its real
quadratic form and complex native gap/weighted moment from the same
literal matrix formula; no independent fitted Hessian or assumed
complex coercivity. Primary true path bounds/Poincare remain inputs. -/
noncomputable section
namespace XuGap.ActualStationaryPrimaryHessian948
open scoped Matrix InnerProductSpace BigOperators
open Matrix
open XuGap.ActualStationarySliceCoercivity948 XuGap.ActualStationaryRealSliceGap948
open XuGap.ActualStationaryHessianRows948 XuGap.ActualStationarySliceGeometry948
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight
open XuGap.NativeStationaryInverseRow947
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq L]

def hessian (D : Matrix J I ℝ) (Q : Matrix L I ℝ) (M : Matrix J J ℝ) (κ : ℝ) : Matrix I I ℝ :=
  Dᴴ*M*D+κ • (Qᴴ*Q)

theorem euc_product {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (A : Matrix Y X ℝ) (B : Matrix X Z ℝ) (v : EuclideanSpace ℝ Z) :
    Matrix.toEuclideanLin (A*B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  ext i
  simp only [Matrix.toEuclideanLin_apply]
  change ((A*B)*ᵥ (fun j => v j)) i=(A*ᵥ (B*ᵥ fun j => v j)) i
  rw [Matrix.mulVec_mulVec]

theorem euc_sum_smul (A B : Matrix I I ℝ) (κ : ℝ) (v : EuclideanSpace ℝ I) :
    Matrix.toEuclideanLin (A+κ • B) v = Matrix.toEuclideanLin A v+κ • Matrix.toEuclideanLin B v := by
  ext i
  simp [Matrix.toEuclideanLin_apply,Matrix.add_mulVec,Matrix.smul_mulVec_assoc,PiLp.add_apply,PiLp.smul_apply]

theorem hessian_form (D : Matrix J I ℝ) (Q : Matrix L I ℝ) (M : Matrix J J ℝ) (κ : ℝ)
    (v : EuclideanSpace ℝ I) :
    ⟪v,Matrix.toEuclideanLin (hessian D Q M κ) v⟫_ℝ =
      ⟪Matrix.toEuclideanLin D v,Matrix.toEuclideanLin M (Matrix.toEuclideanLin D v)⟫_ℝ +
        κ*‖Matrix.toEuclideanLin Q v‖^2 := by
  rw [hessian,euc_sum_smul,euc_product,euc_product,euc_product,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint,Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [inner_add_right,real_inner_smul_right,LinearMap.adjoint_inner_right,LinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]

theorem hessian_complex_gap (D : Matrix J I ℝ) (Q : Matrix L I ℝ) (M : Matrix J J ℝ) (κ μ C : ℝ)
    (hμ : 0<μ) (hκ : 0<κ) (hC : 0<C)
    (hP : ∀ v : EuclideanSpace ℝ I, ‖v‖^2≤ C*(‖Matrix.toEuclideanLin D v‖^2+‖Matrix.toEuclideanLin Q v‖^2))
    (hM : ∀ w : EuclideanSpace ℝ J, μ*‖w‖^2≤⟪w,Matrix.toEuclideanLin M w⟫_ℝ) :
    let γ := min μ κ/C
    0<γ ∧ ∀ v:EuclideanSpace ℂ I,γ*‖v‖≤‖Matrix.toEuclideanLin (complexification (hessian D Q M κ)) v‖ := by
  have ⟨hγ,hq⟩ := primary_slice_coercivity (Matrix.toEuclideanLin D) (Matrix.toEuclideanLin Q)
      (Matrix.toEuclideanLin M) (Matrix.toEuclideanLin (hessian D Q M κ)) μ κ C hμ hκ hC hP hM (hessian_form D Q M κ)
  exact ⟨hγ,same_complex_gap _ _ hγ hq⟩

end XuGap.ActualStationaryPrimaryHessian948
end

#print axioms XuGap.ActualStationaryPrimaryHessian948.euc_product
#print axioms XuGap.ActualStationaryPrimaryHessian948.hessian_form
#print axioms XuGap.ActualStationaryPrimaryHessian948.hessian_complex_gap
