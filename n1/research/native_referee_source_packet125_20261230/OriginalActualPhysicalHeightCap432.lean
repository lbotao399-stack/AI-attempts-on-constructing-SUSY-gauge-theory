import OriginalActualPhysicalGroupedMinorBound432

namespace OriginalActualPairedGram432
open scoped Matrix BigOperators ComplexOrder
open Matrix Equiv U08Rect
noncomputable section
variable {r n:ℕ}

/-- One measured ordered physical occurrence matrix in the actual paired
spectral basis. This is just an ordering of the columns of the physical B. -/
def physicalSpectralRows (B:Matrix (PIndex n) (PIndex r) ℂ)(e:PIndex r≃Fin (r*2)):
    Matrix (Fin (r*2)) (PIndex n) ℂ:=fun i p=>B p (e.symm i)

theorem actualModeRepresentativeCoeff_complex (B:Matrix (PIndex n) (PIndex r) ℂ)
    (w:Fin n→ℂ)(A:ModeKey n r):
    modeCoeff w B A.val=det (restrictedMatrix (modeRepresentative A) B)*∏i:Fin r,w (modeRepresentative A i):=by
  rw [actualModeRepresentativeKey A,modeCoeff,←modeFiber_key]
  unfold fiberTerm
  rw [normalized_modeFiber_coeff]

/-- Each positive absolute spectral weight is paid twice by the two square
root factors in the selected paired determinant, exactly reproducing the
physical mode coefficient norm without dividing on a zero determinant. -/
theorem actualPhysicalModeCoeffNorm (B:Matrix (PIndex n) (PIndex r) ℂ)(e:PIndex r≃Fin (r*2))
    (w:Fin n→ℂ)(A:ModeKey n r):
    ‖actualPhysicalSelectedMinor (actualScalePhysicalRows (physicalSpectralRows B e) (fun j=>‖w j‖)) e A‖=
      ‖modeCoeff w B A.val‖:=by
  classical
  let E:=modeRepresentative A
  have hm:(physicalModeRows (actualScalePhysicalRows (physicalSpectralRows B e) (fun j=>‖w j‖)) E).submatrix e id=
      (restrictedMatrix E B)ᵀ*samePairDiagonal (fun j=>Real.sqrt ‖w (E j)‖):=by
    ext i j
    unfold samePairDiagonal
    rw [Matrix.mul_diagonal]
    simp [physicalModeRows,actualScalePhysicalRows,physicalSpectralRows,restrictedMatrix]
  unfold actualPhysicalSelectedMinor
  change ‖((physicalModeRows _ E).submatrix e id).det‖ = _
  rw [hm, Matrix.det_mul, Matrix.det_transpose, norm_mul, actualModeRepresentativeCoeff_complex B w A,norm_mul,norm_prod]
  congr 1
  unfold samePairDiagonal
  rw [Matrix.det_diagonal,Fintype.prod_prod_type,norm_prod]
  apply Finset.prod_congr rfl
  intro j _
  simp only [Fintype.prod_bool]
  rw [←pow_two,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (norm_nonneg _)]

/-- Original grouped complete paired spectral coefficient. The upper bound is
in the actual measured complete occurrence rows, not a generic unlabelled
matrix norm or separate probability. -/
theorem actualPhysicalGroupedHeightCap {σ:Type*} [DecidableEq σ](h:Fin n→σ)
    (w:Fin n→ℂ)(B:Matrix (PIndex n) (PIndex r) ℂ)(e:PIndex r≃Fin (r*2)):
    ((actualKeys (ι:=Fin r) (κ:=Fin n)).image (pairedHeightKey h)).sum
       (fun α=>‖((actualKeys (ι:=Fin r) (κ:=Fin n)).filter (fun A=>pairedHeightKey h A=α)).sum (modeCoeff w B)‖) ≤
      Real.sqrt ((r*2).factorial:ℝ)*
      ∑ S:Finset (Fin (r*2)),
        Real.sqrt (∑ A∈(actualKeys (ι:=Fin r) (κ:=Fin n)).attach,
          actualPhysicalLabelD (actualScalePhysicalRows (physicalSpectralRows B e) (fun j=>‖w j‖)) A S)*
        Real.sqrt (∑ A∈(actualKeys (ι:=Fin r) (κ:=Fin n)).attach,
          actualPhysicalLabelD (actualScalePhysicalRows (physicalSpectralRows B e) (fun j=>‖w j‖)) A (Finset.univ\S)):=by
  classical
  apply (actual_grouped_height_l1 h w B).trans
  have hh:=actualPhysicalGroupedMinorBound (actualScalePhysicalRows (physicalSpectralRows B e) (fun j=>‖w j‖)) e
  simp_rw [actualPhysicalModeCoeffNorm B e w] at hh
  rwa [Finset.sum_attach (actualKeys (ι:=Fin r) (κ:=Fin n)) (fun A=>‖modeCoeff w B A‖)] at hh

end
end OriginalActualPairedGram432
#print axioms OriginalActualPairedGram432.actualModeRepresentativeCoeff_complex
#print axioms OriginalActualPairedGram432.actualPhysicalModeCoeffNorm
#print axioms OriginalActualPairedGram432.actualPhysicalGroupedHeightCap
