import ActualOldSharpOddPlaneRawRead432

/-! Actual original odd-24 plane-strength rows under physical
all-AP reflection/axis exchange. One true sign from oriented
plane, one actual spin R† action, actual sorted reversal
identity separate. No arbitrary fitted P_{7/2} row. Source-only. -/
namespace XuGap
noncomputable section
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 SeaTranslations
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem actualOldOddPlaneScalarReflect432(U:Config n)(x:Site n)(μ i j:Fin 4)(h:i≠j)(a:Fin 3):
    curvatureCoord U (reverseSite μ x) i j a=
      actualOldMirrorAxisSign432 μ i*actualOldMirrorAxisSign432 μ j*
        curvatureCoord (mirrored μ U) x i j a:=by
  rw [actualOldCurvatureCoordReflect432 U x i j μ h a]
  unfold actualOldMirrorAxisSign432
  by_cases hi:i=μ <;> by_cases hj:j=μ <;> simp [hi,hj]

theorem actualOldOddPlaneReflectPhysical432(U:Config n)(x:Site n)(μ i j α:Fin 4)(h:i≠j):
    actualOldSourceRowsMove432 (reflection μ)
      (fun _ :Fin 1=>actualOldOddPlaneRead432 U (reverseSite μ x) i j α) 0=
      actualOldOnsiteSpinRow432 x α (fun a=>star (reflectSpin (clifford μ))*
        (((actualOldMirrorAxisSign432 μ i*actualOldMirrorAxisSign432 μ j*
          curvatureCoord (mirrored μ U) x i j a:ℝ):ℂ) • (1:Matrix (Fin 4) (Fin 4) ℂ))):=by
  rw [actualOldOddPlaneOnsite432]
  apply actualOldOnsiteSpinSourceTransform432 (reflection μ) (reversePerm μ)
    (reflectSpin (clifford μ)) (actualOldMirrorSpinEntry432 μ) x α _ _
    (by rw [reflect_star,reflect_square]) (by rw [reflect_star,reflect_square])
  intro a
  rw [actualOldOddPlaneScalarReflect432 U x μ i j h a]
  simp [mul_smul_comm,smul_mul_assoc]

theorem actualOldOddPlaneExchangePhysical432(U:Config n)(x:Site n){i j:Fin 4}(h:i≠j)
    (ρ σ α:Fin 4):
    actualOldSourceRowsMove432 (exchangeAxes h)
      (fun _ :Fin 1=>actualOldOddPlaneRead432 U (relabel (Equiv.swap i j) x)
        (Equiv.swap i j ρ) (Equiv.swap i j σ) α) 0=
      actualOldOnsiteSpinRow432 x α (fun a=>star (reflectSpin (bisector h))*
        ((curvatureCoord (renameLinks (Equiv.swap i j) U) x ρ σ a:ℂ) •
          (1:Matrix (Fin 4) (Fin 4) ℂ))):=by
  rw [actualOldOddPlaneOnsite432]
  apply actualOldOnsiteSpinSourceTransform432 (exchangeAxes h) (siteAxes (Equiv.swap i j))
    (reflectSpin (bisector h)) (actualOldExchangeSpinEntry432 h) x α _ _
    (by rw [reflect_star,reflect_square]) (by rw [reflect_star,reflect_square])
  intro a
  rw [actualOldCurvatureCoordRename432]
  simp [mul_smul_comm,smul_mul_assoc]

end
end XuGap
