import XuGap.ActualOriginalCovarianceRootFloor
namespace XuGap
noncomputable section
open Matrix
variable {n:Type} [Fintype n] [DecidableEq n]
/-- Original actual selected covariance floor, stated as the usual PSD
form by the window source, gives the eigenfloor in its own spectral
basis. No basis is shared with the flat comparison covariance. -/
theorem actualCovarianceEigenFloor (C:Matrix n n ℝ)(hC:C.PosSemidef)
    (a:ℝ)(hLo:(C-a • (1:Matrix n n ℝ)).PosSemidef):
    ∀ i,a≤hC.1.eigenvalues i:=by
  let U:Matrix n n ℝ:=hC.1.eigenvectorUnitary
  let d:n→ℝ:=fun i=>hC.1.eigenvalues i-a
  have hUU:U.conjTranspose*U=1:=by
    change (star hC.1.eigenvectorUnitary:Matrix n n ℝ)*(hC.1.eigenvectorUnitary:Matrix n n ℝ)=1
    exact unitary.coe_star_mul_self _
  have hspec:C=U*diagonal (fun i=>hC.1.eigenvalues i)*U.conjTranspose:=by
    simpa [U] using hC.1.spectral_theorem
  have he:U.conjTranspose*(C-a • (1:Matrix n n ℝ))*U=diagonal d:=by
    rw [mul_sub,sub_mul,hspec,Matrix.mul_smul,smul_mul_assoc,mul_one,hUU]
    rw [show U.conjTranspose*(U*diagonal (fun i=>hC.1.eigenvalues i)*U.conjTranspose)*U=
        (U.conjTranspose*U)*diagonal (fun i=>hC.1.eigenvalues i)*(U.conjTranspose*U) by noncomm_ring,hUU,one_mul,mul_one]
    ext i j
    by_cases hij:i=j <;> simp [d,hij,Matrix.diagonal_apply,Matrix.one_apply]
  have hp:=hLo.conjTranspose_mul_mul_same U
  rw [he] at hp
  intro i
  exact sub_nonneg.mp ((posSemidef_diagonal_iff.mp hp) i)
/-- The actual selected PSD covariance floor directly gives its canonical
root quadratic floor, the exact input for the Sylvester estimate. -/
theorem actualCovarianceSelectedRootFloor (C:Matrix n n ℝ)(hC:C.PosSemidef)
    (κ:ℝ)(hκ:0≤κ)(hLo:(C-κ^2 • (1:Matrix n n ℝ)).PosSemidef):
    ∀ v:n→ℝ,κ*(∑ i,(v i)^2)≤∑ i,∑ j,v i*hC.sqrt i j*v j:=
  actualCovarianceRootFloorForm _ _ (actualCovarianceRootFloor C hC κ hκ (actualCovarianceEigenFloor C hC _ hLo))
#print axioms actualCovarianceEigenFloor
#print axioms actualCovarianceSelectedRootFloor
end
end XuGap
