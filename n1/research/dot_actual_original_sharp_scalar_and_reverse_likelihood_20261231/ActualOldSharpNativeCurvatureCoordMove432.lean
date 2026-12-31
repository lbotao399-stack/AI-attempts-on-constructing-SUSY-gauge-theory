import ActualOldSharpNativeCloverReflect432

/-! Actual original physical curvature coefficients from the
same literal fundamental clover. Preserve physical generator
−iσ/2, all ordered gamma-bivector labels and their existing
half factor. Source-only. -/
namespace XuGap
noncomputable section
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 SeaTranslations
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

def actualOldMirrorAxisSign432(μ i:Fin 4):ℝ:=if i=μ then -1 else 1

theorem actualOldCurvatureCoordTranslate432(U:Config n)(ν:Fin 4)(x:Site n)(i j:Fin 4)(a:Fin 3):
    curvatureCoord (step ν U) x i j a=curvatureCoord U (advance x ν) i j a:=by
  simp only [curvatureCoord,actualOldCloverTranslate432]

theorem actualOldCurvatureCoordRename432(p:Equiv.Perm (Fin 4))(U:Config n)(x:Site n)
    (i j:Fin 4)(a:Fin 3):
    curvatureCoord (renameLinks p U) x i j a=curvatureCoord U (relabel p x) (p i) (p j) a:=by
  simp only [curvatureCoord,actualOldCloverRename432]

theorem actualOldCurvatureCoordReflect432(U:Config n)(x:Site n)(i j μ:Fin 4)
    (h:i≠j)(a:Fin 3):
    curvatureCoord (mirrored μ U) x i j a=
      actualOldMirrorAxisSign432 μ i*actualOldMirrorAxisSign432 μ j*
        curvatureCoord U (reverseSite μ x) i j a:=by
  by_cases hi:i=μ
  · subst i
    rw [curvatureCoord,actualOldCloverReflectFirst432 U x μ j h,curvatureCoord]
    simp [actualOldMirrorAxisSign432,h.symm,Matrix.mul_neg,traceReal]
  · by_cases hj:j=μ
    · subst j
      rw [curvatureCoord,actualOldCloverReflectSecond432 U x i μ hi,curvatureCoord]
      simp [actualOldMirrorAxisSign432,hi,Matrix.mul_neg,traceReal]
    · simp [curvatureCoord,actualOldCloverReflectNeither432 U x i j μ hi hj,
        actualOldMirrorAxisSign432,hi,hj]

theorem actualOldCurvatureSpinTranslate432(U:Config n)(ν:Fin 4)(x:Site n)(a:Fin 3):
    curvatureSpin (step ν U) x a=curvatureSpin U (advance x ν) a:=by
  simp only [curvatureSpin,actualOldCurvatureCoordTranslate432]

theorem actualOldCurvatureTraceRowTranslate432(U:Config n)(ν:Fin 4)(x:Site n)
    (α:Fin 4)(l:Fin 4)(a:Fin 3):
    curvatureTraceRow (step ν U) x α (x,l,a)=curvatureTraceRow U (advance x ν) α (advance x ν,l,a):=by
  simp [curvatureTraceRow,actualOldCurvatureSpinTranslate432]

theorem actualOldSupercurrentRowTranslate432(U:Config n)(ν:Fin 4)(x:Site n)
    (μ α l:Fin 4)(a:Fin 3):
    supercurrentRow (step ν U) x μ α (x,l,a)=supercurrentRow U (advance x ν) μ α (advance x ν,l,a):=by
  simp [supercurrentRow,actualOldCurvatureSpinTranslate432]

end
end XuGap
