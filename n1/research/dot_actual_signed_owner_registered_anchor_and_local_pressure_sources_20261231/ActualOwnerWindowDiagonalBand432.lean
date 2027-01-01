import ActualOwnerLocalLogIntegralCap432
import OriginalActualPrincipalGramSpectral851
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-! Actual selected local Gram reciprocal diagonal interval from
its true global spectral band and the existing exact principal
submatrix proof. Applies to actual A and same-tag Ahat separately;
the two windows need not have equal domains. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open XuGap.ActualPhysicalWindowResidual851 XuGap.ActualPrincipalGramSpectral851
open scoped BigOperators Matrix

theorem actualOwnerRealEigenBand432 {I:Type}[Fintype I][DecidableEq I]
    (A:Matrix I I ℝ)(hA:A.IsHermitian)(m M:ℝ)
    (hl:(A-m•(1:Matrix I I ℝ)).PosSemidef)
    (hu:(M•(1:Matrix I I ℝ)-A).PosSemidef)(i:I):
    m≤hA.eigenvalues i ∧ hA.eigenvalues i≤M:=by
  let v:=hA.eigenvectorBasis i
  have hv:star (⇑v) ⬝ᵥ (⇑v)=1:=by
    rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct]
    simp [inner_self_eq_norm_sq_to_K,v,hA.eigenvectorBasis.orthonormal.1 i]
  have hAv:A*ᵥ ⇑v=(hA.eigenvalues i)•⇑v:=hA.mulVec_eigenvectorBasis i
  have h1:=hl.dotProduct_mulVec_nonneg (⇑v)
  have h2:=hu.dotProduct_mulVec_nonneg (⇑v)
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,hAv,dotProduct_sub,
    dotProduct_smul,dotProduct_smul,hv] at h1 h2
  simp only [smul_eq_mul,mul_one] at h1 h2
  exact ⟨by linarith,by linarith⟩

theorem actualOwnerRealInverseSpectral432 {I:Type}[Fintype I][DecidableEq I]
    (A:Matrix I I ℝ)(hA:A.IsHermitian)(hλ:∀i,hA.eigenvalues i≠0):
    A⁻¹=(hA.eigenvectorUnitary:Matrix I I ℝ)*
      Matrix.diagonal (fun i=>(hA.eigenvalues i)⁻¹)*
      star (hA.eigenvectorUnitary:Matrix I I ℝ):=by
  let U:Matrix I I ℝ:=hA.eigenvectorUnitary
  have hUU:U*star U=1:=Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.property
  have hU'U:star U*U=1:=Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hSpec:A=U*Matrix.diagonal hA.eigenvalues*star U:=hA.spectral_theorem
  have hD:Matrix.diagonal hA.eigenvalues*Matrix.diagonal (fun i=>(hA.eigenvalues i)⁻¹)=1:=by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h:i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,h,hλ]
  apply Matrix.inv_eq_right_inv
  rw [hSpec]
  calc
    _=U*(Matrix.diagonal hA.eigenvalues*(star U*U)*
      Matrix.diagonal (fun i=>(hA.eigenvalues i)⁻¹))*star U:=by noncomm_ring
    _=1:=by rw [hU'U,Matrix.mul_one,hD,Matrix.mul_one,hUU]

theorem actualOwnerRealInverseDiagonalBand432 {I:Type}[Fintype I][DecidableEq I]
    (A:Matrix I I ℝ)(hA:A.IsHermitian)(m M:ℝ)(hm:0<m)(hM:m≤M)
    (hl:(A-m•(1:Matrix I I ℝ)).PosSemidef)
    (hu:(M•(1:Matrix I I ℝ)-A).PosSemidef)(i:I):
    M⁻¹≤A⁻¹ i i ∧ A⁻¹ i i≤m⁻¹:=by
  let U:Matrix I I ℝ:=hA.eigenvectorUnitary
  have hband:=actualOwnerRealEigenBand432 A hA m M hl hu
  have hλ:∀j,hA.eigenvalues j≠0:=fun j=>(hm.trans_le (hband j).1).ne'
  have hweight:∑j:I,(U i j)^2=1:=by
    have hUU:U*star U=1:=Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.property
    have he:=congrFun (congrFun hUU i) i
    simpa [Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply,pow_two] using he
  have hread:A⁻¹ i i=∑j:I,(U i j)^2*(hA.eigenvalues j)⁻¹:=by
    rw [actualOwnerRealInverseSpectral432 A hA hλ]
    simp only [Matrix.mul_apply,Matrix.mul_diagonal,Matrix.star_apply,star_trivial]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hread]
  constructor
  · calc
      _=∑j:I,(U i j)^2*M⁻¹:=by rw [←Finset.sum_mul,hweight,one_mul]
      _≤_:=Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left
        (inv_le_inv_of_le (hm.trans_le (hband j).1) (hband j).2) (sq_nonneg _))
  · calc
      _≤∑j:I,(U i j)^2*m⁻¹:=Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left
        (inv_le_inv_of_le hm (hband j).1) (sq_nonneg _))
      _=_:=by rw [←Finset.sum_mul,hweight,one_mul]

theorem actualOwnerWindowDiagonalBand432 {G:Type}[Fintype G][DecidableEq G]
    (A:Matrix G G ℝ)(O:NativeWindowRoster G)(i:G)(m M:ℝ)
    (hm:0<m)(hM:m≤M)(hA:A.PosDef)
    (hl:(A-m•(1:Matrix G G ℝ)).PosSemidef)
    (hu:(M•(1:Matrix G G ℝ)-A).PosSemidef)(u:ℝ)(hu0:0≤u):
    (M+u)⁻¹≤actualRtilde A O u i i ∧ actualRtilde A O u i i≤(m+u)⁻¹:=by
  let B:=actualLocalGram A O u i
  have hB:B.PosDef:=actualLocalGramPosDef A hA O u hu0 i
  have hlU:((A+u•(1:Matrix G G ℝ))-(m+u)•(1:Matrix G G ℝ)).PosSemidef:=by
    convert hl using 1
    rw [add_smul]
    abel
  have huU:((M+u)•(1:Matrix G G ℝ)-(A+u•(1:Matrix G G ℝ))).PosSemidef:=by
    convert hu using 1
    rw [add_smul]
    abel
  obtain ⟨hlB,huB⟩:=actualPrincipalBounds (A+u•(1:Matrix G G ℝ))
    (O.embed i) (m+u) (M+u) hlU huU
  simpa [actualRtilde,O.center] using actualOwnerRealInverseDiagonalBand432 B hB.1
    (m+u) (M+u) (by linarith) (by linarith) hlB huB (O.index i)

/-- Literal old/first full physical local determinant magnitude
supplier from actual global bands for both same-sector matrices.
The no-hole same-tag requirement concerns source identity,
not this diagonal numerical inequality. -/
theorem actualOwnerPhysicalPairedLogFromSpectral432
    {E:Type}[Fintype E][DecidableEq E]
    (A Aflat:Matrix (E×Fin 3) (E×Fin 3) ℝ)(O Oflat:NativeWindowRoster (E×Fin 3))
    (e:E)(m M:ℝ)(hm:0<m)(hM:m≤M)(hA:A.PosDef)(hF:Aflat.PosDef)
    (hl:(A-m•(1:Matrix (E×Fin 3) (E×Fin 3) ℝ)).PosSemidef)
    (hu:(M•(1:Matrix (E×Fin 3) (E×Fin 3) ℝ)-A).PosSemidef)
    (hlF:(Aflat-m•(1:Matrix (E×Fin 3) (E×Fin 3) ℝ)).PosSemidef)
    (huF:(M•(1:Matrix (E×Fin 3) (E×Fin 3) ℝ)-Aflat).PosSemidef):
    ((-actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (.localPair e):ℝ):ℂ).re≤
      3*M/(2*m):=
  actualOwnerPhysicalPairedLocalLogCap432 A Aflat O Oflat e m M hm hM
    (fun c u hu0=>actualOwnerWindowDiagonalBand432 A O (e,c) m M hm hM hA hl hu u hu0)
    (fun c u hu0=>actualOwnerWindowDiagonalBand432 Aflat Oflat (e,c) m M hm hM hF hlF huF u hu0)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOwnerPhysicalPairedLogFromSpectral432
