import ActualOldNativeSineZeroExtensionCore432
import ActualOldNativeLinearRowDiffCore432

/-! True original direct/transported curvature row comparison using
one physical sine zero extension and literal uncut Fourier ell.
Local retained nonzero coefficient support only; no global weak raw U. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairPathCompatibility851
noncomputable section
open scoped BigOperators Matrix
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "F" => RegisteredFace N.val
def actualOldNativePhysicalCurvVec432(U:Config N.val):F×Fin 3→ℝ:=fun q=>
  curvature (plaquetteGroup U q.1.1 (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1)) q.2
def actualOldNativeUncutEllMatrix432(S:ActualDiagonalPoleSplit)(σ cd:ℝ)(B:ActualRootBounds):
    Matrix (F×Fin 3) (F×Fin 3) ℝ:=fun p q=>
  actualOldUncutFlatCanonical432 (restrictActualRealMomentum (actualEllSymbol S σ cd B))
    p.1.1 q.1.1 p.1.2 q.1.2 p.2 q.2
theorem actualOldNativeRealJCurvatureRowSplit432(S:ActualDiagonalPoleSplit)(σ cd:ℝ)(B:ActualRootBounds)
    (A:Site N.val→Fin 4×Fin 3→ℝ)(f:FC F):
    actualOldNativeRealJCurvature432 S σ cd B (actualOldNativeRealCurl432 A) f=
      if f.2.1=0 then Real.sqrt cd*actualOldNativeRealCurl432 A (f.1,f.2.2)
      else (actualOldNativeUncutEllMatrix432 S σ cd B *ᵥ actualOldNativeRealCurl432 A) (f.1,f.2.2):=rfl
theorem actualOldNativeRealJCurvatureLocal432(S:ActualDiagonalPoleSplit)(σ cd:ℝ)(B:ActualRootBounds)
    (U:Config N.val)(P:Finset (Link N.val))(δ C D:ℝ)(hδ:0≤δ)(hC:0≤C)(hD:0≤D)
    (Lcut:Matrix (F×Fin 3) (F×Fin 3) ℝ)(f:FC F)
    (hWeak:∀e∈P,chord (U e)≤δ)
    (hOwn:∀e∈actualRouteReads f.1.1
      (physicalPlaquetteRoute (orderedFaceAxis f.1.2 0) (orderedFaceAxis f.1.2 1)),e∈P)
    (hSecondary:∀q:F×Fin 3,Lcut (f.1,f.2.2) q≠0→∀e∈actualRouteReads q.1.1
      (physicalPlaquetteRoute (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1)),e∈P)
    (hRow:∑q,|Lcut (f.1,f.2.2) q|≤C)
    (hDiff:∑q,|Lcut (f.1,f.2.2) q-actualOldNativeUncutEllMatrix432 S σ cd B (f.1,f.2.2) q|≤D):
    |(if f.2.1=0 then Real.sqrt cd*actualOldNativePhysicalCurvVec432 U (f.1,f.2.2)
      else (Lcut *ᵥ actualOldNativePhysicalCurvVec432 U) (f.1,f.2.2))-
      actualOldNativeRealJCurvature432 S σ cd B
        (actualOldNativeRealCurl432 (actualOldNativeSineZeroField432 U P)) f|≤
      Real.sqrt cd*(8*δ^2)+C*(8*δ^2)+D*(4*δ):=by
  rw [actualOldNativeRealJCurvatureRowSplit432]
  by_cases h:f.2.1=0
  · rw [if_pos h,if_pos h,←mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have hh:=actualOldNativeSineCurlLocal432 U P δ hδ hWeak (f.1,f.2.2) hOwn
    exact (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)).trans (by linarith [mul_nonneg hC (by positivity:0≤8*δ^2),mul_nonneg hD (by positivity:0≤4*δ)])
  · rw [if_neg h,if_neg h]
    apply (actualOldPhysicalLinearRowDiff432 Lcut (actualOldNativeUncutEllMatrix432 S σ cd B)
      (actualOldNativePhysicalCurvVec432 U) (actualOldNativeRealCurl432 (actualOldNativeSineZeroField432 U P))
      (f.1,f.2.2) C D (4*δ) (8*δ^2) (by positivity) (by positivity) hRow hDiff
      (actualOldNativeSineCurlBound432 U P δ hδ hWeak)
      (fun q hq=>actualOldNativeSineCurlLocal432 U P δ hδ hWeak q (hSecondary q hq))).trans
    linarith [mul_nonneg (Real.sqrt_nonneg cd) (by positivity:0≤8*δ^2)]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRealJCurvatureLocal432
