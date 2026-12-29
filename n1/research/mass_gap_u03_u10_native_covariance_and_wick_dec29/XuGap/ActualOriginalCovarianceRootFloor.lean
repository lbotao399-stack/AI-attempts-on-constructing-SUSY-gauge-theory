import XuGap.ActualOriginalCovarianceRootWhitening
import Mathlib.Data.Real.StarOrdered
namespace XuGap
noncomputable section
open Matrix
open scoped BigOperators
variable {n:Type} [Fintype n] [DecidableEq n]
/-- The lower floor of the true selected covariance transfers to its
canonical real square root by its OWN spectral theorem, not by assuming
the comparison covariance shares its eigenvectors. -/
theorem actualCovarianceRootFloor (C:Matrix n n ℝ)(hC:C.PosSemidef)
    (κ:ℝ)(hκ:0≤κ)(hEig:∀ i,κ^2≤hC.1.eigenvalues i):
    (hC.sqrt-κ • (1:Matrix n n ℝ)).PosSemidef:=by
  let U:Matrix n n ℝ:=hC.1.eigenvectorUnitary
  let d:n→ℝ:=fun i=>Real.sqrt (hC.1.eigenvalues i)-κ
  have hd:∀ i,0≤d i:=by
    intro i
    unfold d
    exact sub_nonneg.mpr (Real.le_sqrt hκ (hC.eigenvalues_nonneg i) |>.mpr (hEig i))
  have hU:U*U.conjTranspose=1:=by
    change (hC.1.eigenvectorUnitary:Matrix n n ℝ)*(star hC.1.eigenvectorUnitary:Matrix n n ℝ)=1
    exact unitary.coe_mul_star_self _
  have hUT:U*U.transpose=1:=by simpa using hU
  have he:hC.sqrt-κ • (1:Matrix n n ℝ)=U*diagonal d*U.conjTranspose:=by
    unfold Matrix.PosSemidef.sqrt d
    change U*diagonal (fun i=>Real.sqrt (hC.1.eigenvalues i))*U.conjTranspose-κ • 1=
      U*diagonal (fun i=>Real.sqrt (hC.1.eigenvalues i)-κ)*U.conjTranspose
    rw [show diagonal (fun i=>Real.sqrt (hC.1.eigenvalues i)-κ)=
      diagonal (fun i=>Real.sqrt (hC.1.eigenvalues i))-κ • (1:Matrix n n ℝ) by
        ext i j; by_cases h:i=j <;> simp [h,Matrix.diagonal_apply,Matrix.one_apply]]
    simp [mul_sub,sub_mul,Matrix.mul_smul,smul_mul_assoc,hU,hUT]
  rw [he]
  exact (posSemidef_diagonal_iff.mpr hd).mul_mul_conjTranspose_same U
/-- Translate the actual PSD root floor to the real quadratic hypothesis of
the Sylvester energy. -/
theorem actualCovarianceRootFloorForm (S:Matrix n n ℝ)(κ:ℝ)
    (hS:(S-κ • (1:Matrix n n ℝ)).PosSemidef):
    ∀ v:n→ℝ,κ*(∑ i,(v i)^2)≤∑ i,∑ j,v i*S i j*v j:=by
  intro v
  have h:=hS.2 v
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,dotProduct_sub,dotProduct_smul] at h
  have hneg:0≤(∑ i,∑ j,v i*S i j*v j)-κ*(∑ i,(v i)^2):=by
    simpa [dotProduct,Matrix.mulVec,Finset.mul_sum,mul_assoc,pow_two] using h
  exact sub_nonneg.mp hneg
#print axioms actualCovarianceRootFloor
#print axioms actualCovarianceRootFloorForm
end
end XuGap
