import ActualHistoryHermitianSpectralBounds432

/-! Exact finite algebra: nonzero reciprocal spectrum of
invertible Hermitian matrix, using true matrix inverse.
No replacement eigenvalue model. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped Matrix ComplexOrder

theorem actualHistMatrixInverseSpectrum432 {K:Type}[Fintype K][DecidableEq K]
    (A:Matrix K K ℂ)(hA:IsUnit A)(z:ℂ)(hz:z∈spectrum ℂ A⁻¹):
    z≠0∧z⁻¹∈spectrum ℂ A:=by
  have hAi:IsUnit A⁻¹:=Matrix.isUnit_nonsing_inv_iff.mpr hA
  have hDet:= (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hz0:z≠0:=by
    intro h
    subst z
    change ¬IsUnit (algebraMap ℂ (Matrix K K ℂ) 0-A⁻¹) at hz
    simp only [map_zero,zero_sub] at hz
    exact hz hAi.neg
  refine ⟨hz0,?_⟩
  intro hn
  have hU:IsUnit (algebraMap ℂ (Matrix K K ℂ) z⁻¹-A):=
    hn
  have hScalar:IsUnit (algebraMap ℂ (Matrix K K ℂ) (-z)):=
    (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hz0)).map _
  let B:=algebraMap ℂ (Matrix K K ℂ) z-A⁻¹
  have hEq:B*A=algebraMap ℂ (Matrix K K ℂ) (-z)*
    (algebraMap ℂ (Matrix K K ℂ) z⁻¹-A):=by
    dsimp [B]
    rw [sub_mul,mul_sub,Matrix.nonsing_inv_mul A hDet,←map_mul]
    have h: -z*z⁻¹=-(1:ℂ):=by field_simp [hz0]
    rw [h,map_neg,map_one,map_neg,neg_mul,sub_neg_eq_add]
    abel
  have hProd:IsUnit (B*A):=hEq.symm ▸ hScalar.mul hU
  have hB:IsUnit B:=by
    have hU':IsUnit ((B*A)*A⁻¹):=hProd.mul hAi
    simpa only [mul_assoc,Matrix.mul_nonsing_inv A hDet,mul_one] using hU'
  exact hz hB

theorem actualHistSpectrumAddScalar432 {K:Type}[Fintype K][DecidableEq K]
    (A:Matrix K K ℂ)(z:ℂ)(c:ℝ)
    (hz:z∈spectrum ℂ (A-(c:ℂ) • (1:Matrix K K ℂ))):
    z+(c:ℂ)∈spectrum ℂ A:=by
  change ¬IsUnit (algebraMap ℂ (Matrix K K ℂ) z-
    (A-(c:ℂ) • (1:Matrix K K ℂ))) at hz
  change ¬IsUnit (algebraMap ℂ (Matrix K K ℂ) (z+(c:ℂ))-A)
  have he:algebraMap ℂ (Matrix K K ℂ) (c:ℂ)=(c:ℂ) • (1:Matrix K K ℂ):=Algebra.algebraMap_eq_smul_one _
  rwa [map_add,he,show algebraMap ℂ (Matrix K K ℂ) z+(c:ℂ) • (1:Matrix K K ℂ)-A=
    algebraMap ℂ (Matrix K K ℂ) z-(A-(c:ℂ) • (1:Matrix K K ℂ)) by abel]

/-- Actual positive matrix inverse spectrum has reciprocal
bounds when the original Hermitian matrix has true lower and
upper eigenvalue bounds. -/
theorem actualHistPositiveInverseSpectrumInterval432
    {K:Type}[Fintype K][DecidableEq K](A:Matrix K K ℂ)(hA:A.PosDef)
    (m M:ℝ)(hm:0<m)(hM:0<M)
    (hLow:(A-(m:ℂ) • (1:Matrix K K ℂ)).PosSemidef)
    (hHigh:∀i,hA.1.eigenvalues i≤M)
    (z:ℂ)(hz:z∈spectrum ℂ A⁻¹):
    ∃x:ℝ,M⁻¹≤x ∧ x≤m⁻¹ ∧ z=(x:ℂ):=by
  obtain ⟨hz0,hRec⟩:=actualHistMatrixInverseSpectrum432 A hA.isUnit z hz
  rw [hA.1.spectrum_eq_image_range] at hRec
  obtain ⟨x,⟨i,rfl⟩,he⟩:=hRec
  have hl:=actualHistHermitianEigenLower432 A hA.1 m hLow i
  have hp:0<hA.1.eigenvalues i:=hm.trans_le hl
  change ((hA.1.eigenvalues i : ℝ) : ℂ) = z⁻¹ at he
  have hzEq : z = (((hA.1.eigenvalues i)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv,he,inv_inv]
  exact ⟨(hA.1.eigenvalues i)⁻¹,
    (inv_le_inv₀ hM hp).mpr (hHigh i),
    (inv_le_inv₀ hp hm).mpr hl,hzEq⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistPositiveInverseSpectrumInterval432
