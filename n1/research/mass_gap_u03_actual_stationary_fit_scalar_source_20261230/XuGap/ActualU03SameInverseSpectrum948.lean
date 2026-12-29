import XuGap.ActualU03EigenpairRow948
import Mathlib.LinearAlgebra.Matrix.PosDef
noncomputable section
namespace XuGap.ActualU03SameInverseSpectrum948
open scoped BigOperators Matrix ComplexOrder
open Matrix
variable {I:Type*}[Fintype I][DecidableEq I]
theorem actual_same_inverse_spectrum_real (A Q:Matrix I I ℝ)(hA:A.PosSemidef)
    (hQA:Q*A=1) (B C:ℝ)(hC:0<C)
    (hAr:∀ i,∑ j,‖A i j‖≤B)(hQr:∀ i,∑ j,‖Q i j‖≤C)(j:I):
    1/C≤hA.1.eigenvalues j ∧ hA.1.eigenvalues j≤B:=by
  exact actual_row_eigenpair_interval A Q hQA B C hC hAr hQr j
    (⇑(hA.1.eigenvectorBasis j)) (hA.1.eigenvalues j)
    (hA.1.eigenvectorBasis.orthonormal.ne_zero j) (hA.1.mulVec_eigenvectorBasis j) (hA.eigenvalues_nonneg j)

theorem actual_same_inverse_spectrum_complex (A Q:Matrix I I ℂ)(hA:A.PosSemidef)
    (hQA:Q*A=1) (B C:ℝ)(hC:0<C)
    (hAr:∀ i,∑ j,‖A i j‖≤B)(hQr:∀ i,∑ j,‖Q i j‖≤C)(j:I):
    1/C≤hA.1.eigenvalues j ∧ hA.1.eigenvalues j≤B:=by
  exact actual_row_eigenpair_interval A Q hQA B C hC hAr hQr j
    (⇑(hA.1.eigenvectorBasis j)) (hA.1.eigenvalues j)
    (hA.1.eigenvectorBasis.orthonormal.ne_zero j) (hA.1.mulVec_eigenvectorBasis j) (hA.eigenvalues_nonneg j)

end XuGap.ActualU03SameInverseSpectrum948
end
#print axioms XuGap.ActualU03SameInverseSpectrum948.actual_same_inverse_spectrum_real
#print axioms XuGap.ActualU03SameInverseSpectrum948.actual_same_inverse_spectrum_complex
