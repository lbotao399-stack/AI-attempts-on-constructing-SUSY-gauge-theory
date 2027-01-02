import ActualOldNativeGaussianCovariancePartition432
/-! Invert actual positive covariance upper bound, not a newly fitted
precision. Genuine unitary diagonalization of the same C, retaining
all finite physical coordinates. -/
namespace Step17Source.Occupied.Marked
open XuGap Matrix
open scoped Matrix BigOperators
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeGaussianCovarianceUpperInvFloor432(C:Matrix I I ℝ)(hC:C.PosDef)(B:ℝ)(hB:0<B)
    (hUpper:(B•(1:Matrix I I ℝ)-C).PosSemidef):
    (C⁻¹-B⁻¹•(1:Matrix I I ℝ)).PosSemidef:=by
  let U:Matrix I I ℝ:=hC.1.eigenvectorUnitary
  let eig:=hC.1.eigenvalues
  let D:=Matrix.diagonal eig
  have hU:star U*U=1:=Unitary.coe_star_mul_self hC.1.eigenvectorUnitary
  have hU':U*star U=1:=Unitary.coe_mul_star_self hC.1.eigenvectorUnitary
  have hDiag:star U*C*U=D:=by
    simpa [U,D,eig,Function.comp_def,Unitary.conjStarAlgAut_star_apply] using hC.1.conjStarAlgAut_star_eigenvectorUnitary
  have heig:∀i,eig i≤B:=by
    have h:=hUpper.conjTranspose_mul_mul_same U
    change (star U*(B•(1:Matrix I I ℝ)-C)*U).PosSemidef at h
    have he:star U*(B•(1:Matrix I I ℝ)-C)*U=Matrix.diagonal (fun i=>B-eig i):=by
      rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hU,hDiag]
      ext i j
      by_cases hij:i=j <;> simp [D,Matrix.diagonal_apply,Matrix.one_apply,hij]
    rw [he] at h
    exact fun i=>sub_nonneg.mp ((Matrix.posSemidef_diagonal_iff.mp h) i)
  have hCU:C*U=U*D:=by
    rw [←hDiag,←Matrix.mul_assoc U (star U*C) U,←Matrix.mul_assoc U (star U) C,hU',Matrix.one_mul]
  have hInv:C⁻¹=U*Matrix.diagonal (fun i=>(eig i)⁻¹)*star U:=by
    apply Matrix.inv_eq_right_inv
    have hunit:(fun i=>eig i*(eig i)⁻¹)=fun _=>1:=funext fun i=>mul_inv_cancel₀ (hC.eigenvalues_pos i).ne'
    calc
      _=(C*U)*Matrix.diagonal (fun i=>(eig i)⁻¹)*star U:=by noncomm_ring
      _=U*(D*Matrix.diagonal (fun i=>(eig i)⁻¹))*star U:=by rw [hCU];noncomm_ring
      _=1:=by dsimp only [D];rw [Matrix.diagonal_mul_diagonal,hunit,Matrix.diagonal_one,Matrix.mul_one,hU']
  have hD:(Matrix.diagonal (fun i=>(eig i)⁻¹-B⁻¹)).PosSemidef:=Matrix.PosSemidef.diagonal
    (fun i=>sub_nonneg.mpr (inv_le_inv₀ hB (hC.eigenvalues_pos i) |>.2 (heig i)))
  have h:=hD.mul_mul_conjTranspose_same U
  change (U*Matrix.diagonal (fun i=>(eig i)⁻¹-B⁻¹)*star U).PosSemidef at h
  have he:U*Matrix.diagonal (fun i=>(eig i)⁻¹-B⁻¹)*star U=C⁻¹-B⁻¹•(1:Matrix I I ℝ):=by
    have hD':Matrix.diagonal (fun i:I=>(eig i)⁻¹-B⁻¹)=Matrix.diagonal (fun i:I=>(eig i)⁻¹)-B⁻¹•(1:Matrix I I ℝ):=by
      ext i j
      by_cases hij:i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hij]
    rw [hD',Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hU',←hInv]
  exact he ▸ h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaussianCovarianceUpperInvFloor432
