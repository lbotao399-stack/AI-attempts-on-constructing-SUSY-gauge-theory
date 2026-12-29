import XuGap.OriginalShortWilsonSlope851
import XuGap.OriginalShortBoxFourier851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable (M:ℝ)(hM:M≠0)(p:Fin 4→ℝ)
 (A:ℝ→ℝ)(u:Fin 4→ℝ→ℝ) (hA:DifferentiableAt ℝ A 0)(hu:∀ j,DifferentiableAt ℝ (u j) 0)
 (hA0:A 0=1)
def originalShortActualDenom851 (t:ℝ):ℝ:=
  originalShortPoleDenom851 (A t) (originalShortWilsonD851 M p t)
    (originalShortWilsonW851 M p t-originalShortWilsonK851 M p t)
    (fun j=>u j t) (fun j=>originalShortWilsonDvec851 M p j t)
include hA0 in
theorem originalShortActualDenom_zero851:
    originalShortActualDenom851 M p A u 0=2:=by
  norm_num [originalShortActualDenom851,originalShortPoleDenom851,originalShortPoleDot851,hA0]
include hM hA hu in
theorem originalShortActualDenom_diff851:DifferentiableAt ℝ (originalShortActualDenom851 M p A u) 0:=by
  have hD: DifferentiableAt ℝ (originalShortWilsonD851 M p) 0:=(originalShortWilsonD_deriv851 M p).differentiableAt
  have hW: DifferentiableAt ℝ (originalShortWilsonW851 M p) 0:=(originalShortWilsonW_deriv851 M p).differentiableAt
  have hk: DifferentiableAt ℝ (originalShortWilsonK851 M p) 0:=(originalShortWilsonK_deriv851 M p).differentiableAt
  have hd:∀ j,DifferentiableAt ℝ (originalShortWilsonDvec851 M p j) 0:=fun j=>(originalShortWilsonDvec_deriv851 M hM p j).differentiableAt
  unfold originalShortActualDenom851 originalShortPoleDenom851 originalShortPoleDot851
  fun_prop
include hM hA hu hA0 in
/-- Same actual pole-removed scalar and 4-vector coefficients of
Bands(5) on every axis/direction. This verifies Spin history(6)
principal slope independently of the older history derivative. -/
theorem originalShortActualPoleSlope851:
    HasDerivAt (fun t=>originalShortWilsonD851 M p t/originalShortActualDenom851 M p A u t) 0 0 ∧
    ∀ j,HasDerivAt (fun t=>(originalShortWilsonD851 M p t*u j t+A t*originalShortWilsonDvec851 M p j t)/
      originalShortActualDenom851 M p A u t) (p j/2) 0:=by
  have hN:=(originalShortActualDenom_diff851 M hM p A u hA hu).hasDerivAt
  have hN0:=originalShortActualDenom_zero851 M p A u hA0
  exact ⟨originalShortPoleScalarSlope851 _ _ _ (originalShortWilsonD_deriv851 M p) hN (originalShortWilsonD_zero851 M p) hN0,
    fun j=>originalShortPoleVectorSlope851 _ _ _ _ _ _ _ _ _
      (originalShortWilsonD_deriv851 M p) hA.hasDerivAt (hu j).hasDerivAt (originalShortWilsonDvec_deriv851 M hM p j) hN
      (originalShortWilsonD_zero851 M p) hA0 (originalShortWilsonDvec_zero851 M p j) hN0⟩
#print axioms originalShortActualDenom_zero851
#print axioms originalShortActualDenom_diff851
#print axioms originalShortActualPoleSlope851
end
end XuGap.NativeSchwartz
