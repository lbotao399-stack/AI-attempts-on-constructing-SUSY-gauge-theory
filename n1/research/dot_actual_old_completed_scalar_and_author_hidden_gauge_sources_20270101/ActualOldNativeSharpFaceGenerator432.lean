import ActualU01SharpNativeVacuumTranslation432
import OriginalActualNativeCurvatureChord851

/-! Literal native face chord under the existing exact all-AP
SeaTranslations reflection/exchange generators. The actual
old count is the sum of sorted face failures; the full
ordered off-diagonal count is twice this count. Source-only. -/
noncomputable section
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualNativeCollarCompensatedStartup
  ActualNativeCurvatureChord851 SeaTranslations
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

def actualOldNativeFaceChord432(U:Config n)(x:Site n)(i j:Fin 4):ℝ:=
  Real.sqrt (actualChordSquared (plaquette U x i j))

theorem actualOldNativeFaceChordGroup432(U:Config n)(x:Site n)(i j:Fin 4):
    actualOldNativeFaceChord432 U x i j=chord (plaquetteGroup U x i j):=by
  rw [actualOldNativeFaceChord432,←plaquette_group_matrix]
  rfl

theorem actualOldNativeFaceChordSwap432(U:Config n)(x:Site n)(i j:Fin 4):
    actualOldNativeFaceChord432 U x i j=actualOldNativeFaceChord432 U x j i:=by
  have h:plaquetteGroup U x i j=(plaquetteGroup U x j i)⁻¹:=by
    unfold plaquetteGroup
    group
  rw [actualOldNativeFaceChordGroup432,actualOldNativeFaceChordGroup432,h,nativeChordInv]

theorem actualOldNativeFaceChordMirrorAlong432(U:Config n){μ j:Fin 4}(h:j≠μ)(x:Site n):
    actualOldNativeFaceChord432 (mirrored μ U) x μ j=
      actualOldNativeFaceChord432 U (flipEnd μ x) μ j:=by
  let z:=flipEnd μ x
  let g:=(U (z,μ))⁻¹
  have e:plaquetteGroup (mirrored μ U) x μ j=
      g*(plaquetteGroup U z μ j)⁻¹*g⁻¹:=by
    unfold plaquetteGroup
    rw [along_link,cross_link h,along_link,cross_link h,flip_cross h]
    change (U (z,μ))⁻¹ * U (z,j) * ((U (advance z j,μ))⁻¹)⁻¹ *
      (U (reverseSite μ x,j))⁻¹ = _
    rw [←flip_edge μ x]
    change g * U (z,j) * ((U (advance z j,μ))⁻¹)⁻¹ * (U (advance z μ,j))⁻¹ = _
    unfold g
    group
  rw [actualOldNativeFaceChordGroup432,actualOldNativeFaceChordGroup432,e,nativeChordConjugate,nativeChordInv]

theorem actualOldNativeFaceChordMirrorTransverse432(U:Config n){μ i j:Fin 4}
    (hi:i≠μ)(hj:j≠μ)(x:Site n):
    actualOldNativeFaceChord432 (mirrored μ U) x i j=
      actualOldNativeFaceChord432 U (reverseSite μ x) i j:=by
  unfold actualOldNativeFaceChord432
  simp only [plaquette,cross_link hi,cross_link hj,reverse_cross hi,reverse_cross hj]

theorem actualOldNativeFaceChordRename432(U:Config n)(p:Equiv.Perm (Fin 4))
    (x:Site n)(i j:Fin 4):
    actualOldNativeFaceChord432 (renameLinks p U) x i j=
      actualOldNativeFaceChord432 U (relabel p x) (p i) (p j):=by
  unfold actualOldNativeFaceChord432
  rw [rename_face]

def actualOldNativeFaceFail432(η:ℝ)(U:Config n)(x:Site n)(i j:Fin 4):ℕ:=
  if η<actualOldNativeFaceChord432 U x i j then 1 else 0

def actualOldNativePlaneFail432(η:ℝ)(U:Config n)(i j:Fin 4):ℕ:=
  ∑x:Site n,actualOldNativeFaceFail432 η U x i j

theorem actualOldNativePlaneFailSwap432(η:ℝ)(U:Config n)(i j:Fin 4):
    actualOldNativePlaneFail432 η U i j=actualOldNativePlaneFail432 η U j i:=by
  unfold actualOldNativePlaneFail432 actualOldNativeFaceFail432
  simp_rw [actualOldNativeFaceChordSwap432 U _ i j]

theorem actualOldNativePlaneFailMirror432(η:ℝ)(U:Config n)(μ i j:Fin 4)(h:i≠j):
    actualOldNativePlaneFail432 η (mirrored μ U) i j=actualOldNativePlaneFail432 η U i j:=by
  by_cases hi:i=μ
  · subst i
    unfold actualOldNativePlaneFail432 actualOldNativeFaceFail432
    simp only [actualOldNativeFaceChordMirrorAlong432 U h.symm]
    exact Equiv.sum_comp ((advancePerm μ).trans (reversePerm μ))
      (fun x=>if η<actualOldNativeFaceChord432 U x μ j then 1 else 0)
  by_cases hj:j=μ
  · subst j
    rw [actualOldNativePlaneFailSwap432 η (mirrored μ U) i μ,
      actualOldNativePlaneFailSwap432 η U i μ]
    unfold actualOldNativePlaneFail432 actualOldNativeFaceFail432
    simp only [actualOldNativeFaceChordMirrorAlong432 U hi]
    exact Equiv.sum_comp ((advancePerm μ).trans (reversePerm μ))
      (fun x=>if η<actualOldNativeFaceChord432 U x μ i then 1 else 0)
  unfold actualOldNativePlaneFail432 actualOldNativeFaceFail432
  simp only [actualOldNativeFaceChordMirrorTransverse432 U hi hj]
  exact Equiv.sum_comp (reversePerm μ) (fun x=>if η<actualOldNativeFaceChord432 U x i j then 1 else 0)

theorem actualOldNativePlaneFailRename432(η:ℝ)(U:Config n)(p:Equiv.Perm (Fin 4))(i j:Fin 4):
    actualOldNativePlaneFail432 η (renameLinks p U) i j=actualOldNativePlaneFail432 η U (p i) (p j):=by
  unfold actualOldNativePlaneFail432 actualOldNativeFaceFail432
  simp only [actualOldNativeFaceChordRename432]
  exact Equiv.sum_comp (siteAxes p) (fun x=>if η<actualOldNativeFaceChord432 U x (p i) (p j) then 1 else 0)

end XuGap
