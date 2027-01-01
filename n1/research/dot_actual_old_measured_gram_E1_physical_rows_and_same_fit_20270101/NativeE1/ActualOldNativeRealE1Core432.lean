import ActualOldNativeFlatJCurvatureMode432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualNativeAdditiveAxialCurl851
open scoped Matrix BigOperators
variable {P:ℕ+}
local instance : NeZero P.val:=⟨P.ne_zero⟩
def actualOldNativeRealCurl432(A:Site P.val→Fin 4×Fin 3→ℝ)
    (f:RegisteredFace P.val×Fin 3):ℝ:=
  let i:=orderedFaceAxis f.1.2 0
  let j:=orderedFaceAxis f.1.2 1
  let x:=f.1.1
  A x (i,f.2)+A (advance x i) (j,f.2)-A (advance x j) (i,f.2)-A x (j,f.2)
theorem actualOldNativeRealCurlRead432(A:Site P.val→Fin 4×Fin 3→ℝ)
    (f:RegisteredFace P.val×Fin 3):
    actualOldNativeRealCurl432 A f=
      curl (fun q=>A q.1 (q.2,f.2)) f.1.1
        (orderedFaceAxis f.1.2 0) (orderedFaceAxis f.1.2 1):=rfl
theorem actualOldNativeRealCurlCast432(A:Site P.val→Fin 4×Fin 3→ℝ)
    (f:RegisteredFace P.val×Fin 3):
    (actualOldNativeRealCurl432 A f:ℂ)=
      actualOldNativeComplexCurl432 (fun x i=>(A x i:ℂ)) f:=by
  unfold actualOldNativeRealCurl432 actualOldNativeComplexCurl432
  push_cast
  rfl
def actualOldNativeRealJCurvature432 (S:ActualDiagonalPoleSplit)(σ cd:ℝ)(B:ActualRootBounds)
    (F:RegisteredFace P.val×Fin 3→ℝ)(f:FC (RegisteredFace P.val)):ℝ:=
  if f.2.1=0 then Real.sqrt cd*F (f.1,f.2.2)
  else ∑q:RegisteredFace P.val×Fin 3,
    actualOldUncutFlatCanonical432 (restrictActualRealMomentum (actualEllSymbol S σ cd B))
      f.1.1 q.1.1 f.1.2 q.1.2 f.2.2 q.2*F q
theorem actualOldNativeRealJCurvatureCast432(S:ActualDiagonalPoleSplit)(σ cd:ℝ)(B:ActualRootBounds)
    (A:Site P.val→Fin 4×Fin 3→ℝ)(f:FC (RegisteredFace P.val)):
    (actualOldNativeRealJCurvature432 S σ cd B (actualOldNativeRealCurl432 A) f:ℂ)=
      actualOldNativeFlatJCurvature432 S σ cd B (actualOldNativeComplexCurl432 (fun x i=>(A x i:ℂ))) f:=by
  unfold actualOldNativeRealJCurvature432 actualOldNativeFlatJCurvature432
  split_ifs
  · push_cast
    rw [actualOldNativeRealCurlCast432]
  · push_cast
    simp_rw [actualOldNativeRealCurlCast432]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRealJCurvatureCast432
