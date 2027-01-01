import ActualHistoryMatrixEntryDetBound432
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-! Finite real-Hermitian spectral estimates in the actual
exterior coordinate type. Lower from the true shifted PSD,
upper from positive trace and actual entry bound. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators Matrix ComplexOrder MatrixOrder

theorem actualHistSpectrumSubtractScalar432 {K:Type}[Fintype K][DecidableEq K]
    (A:Matrix K K ℂ)(z:ℂ)(m:ℝ)(hz:z∈spectrum ℂ A):
    z-(m:ℂ)∈spectrum ℂ (A-(m:ℂ) • (1:Matrix K K ℂ)):=by
  change ¬IsUnit (algebraMap ℂ (Matrix K K ℂ) z-A) at hz
  change ¬IsUnit (algebraMap ℂ (Matrix K K ℂ) (z-(m:ℂ))-
    (A-(m:ℂ) • (1:Matrix K K ℂ)))
  have he:algebraMap ℂ (Matrix K K ℂ) (m:ℂ)=(m:ℂ) • (1:Matrix K K ℂ):=
    Algebra.algebraMap_eq_smul_one _
  rwa [map_sub,he,
    show algebraMap ℂ (Matrix K K ℂ) z-(m:ℂ) • (1:Matrix K K ℂ)-
      (A-(m:ℂ) • (1:Matrix K K ℂ))=algebraMap ℂ (Matrix K K ℂ) z-A by abel]

theorem actualHistHermitianEigenLower432 {K:Type}[Fintype K][DecidableEq K]
    (A:Matrix K K ℂ)(hA:A.IsHermitian)(m:ℝ)
    (hPSD:(A-(m:ℂ) • (1:Matrix K K ℂ)).PosSemidef)(i:K):
    m≤hA.eigenvalues i:=by
  have hm:(hA.eigenvalues i:ℂ)∈spectrum ℂ A:=by
    rw [hA.spectrum_eq_image_range]
    exact ⟨hA.eigenvalues i,⟨i,rfl⟩,rfl⟩
  have hShift:=actualHistSpectrumSubtractScalar432 A (hA.eigenvalues i) m hm
  have h:=((Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg).mp hPSD).2 hShift
  change (0:ℂ)≤(hA.eigenvalues i:ℂ)-(m:ℂ) at h
  rw [←Complex.ofReal_sub] at h
  exact sub_nonneg.mp (by exact_mod_cast h)

theorem actualHistHermitianDetLower432 {K:Type}[Fintype K][DecidableEq K]
    (A:Matrix K K ℂ)(hA:A.IsHermitian)(m:ℝ)(hm:0≤m)
    (hPSD:(A-(m:ℂ) • (1:Matrix K K ℂ)).PosSemidef):
    m^(Fintype.card K)≤‖A.det‖:=by
  rw [hA.det_eq_prod_eigenvalues,norm_prod,←show (∏i:K,m)=m^(Fintype.card K) by simp]
  apply Finset.prod_le_prod
  · intro _ _; exact hm
  · intro i _
    have he:0≤hA.eigenvalues i:=hm.trans (actualHistHermitianEigenLower432 A hA m hPSD i)
    change m ≤ ‖Complex.ofReal (hA.eigenvalues i)‖
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he]
    exact actualHistHermitianEigenLower432 A hA m hPSD i

theorem actualHistPositiveEigenUpperFromEntries432 {K:Type}[Fintype K][DecidableEq K]
    (A:Matrix K K ℂ)(hA:A.PosDef)(C:ℝ)(hC:0≤C)
    (hEntry:∀i,‖A i i‖≤C)(i:K):
    hA.1.eigenvalues i≤(Fintype.card K:ℝ)*C:=by
  have hPos:∀j,0<hA.1.eigenvalues j:=hA.eigenvalues_pos
  calc
    _≤∑j:K,hA.1.eigenvalues j:=Finset.single_le_sum (fun j _=>(hPos j).le) (Finset.mem_univ i)
    _=A.trace.re:=by rw [hA.1.trace_eq_sum_eigenvalues,Complex.re_sum]; simp
    _≤(Fintype.card K:ℝ)*C:=by
      rw [Matrix.trace,Complex.re_sum]
      calc
        _≤∑j:K,C:=Finset.sum_le_sum (fun j _=>((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (hEntry j))
        _=_:=by simp [nsmul_eq_mul]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistHermitianDetLower432
#print axioms Step17Source.Occupied.HardTwo.actualHistPositiveEigenUpperFromEntries432
