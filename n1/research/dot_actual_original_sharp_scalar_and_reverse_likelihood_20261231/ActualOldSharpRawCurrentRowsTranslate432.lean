import ActualOldSharpNativeCurvatureCoordMove432

/-! Actual original raw clover trace and supercurrent rows
under native AP translation: one physical seam factor per
fermion row, actual onsite coordinate moved once. No
fit-normalized or continuum row inferred. Source-only. -/
namespace XuGap
noncomputable section
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 SeaTranslations
  ActualU1BlockShiftU01 ActualU1WilsonFrameU01
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem actualOldSourceRowsTranslateEntry432(ν:Fin 4){k:ℕ}
    (f:Fin k→Slot n→ℂ)(j:Fin k)(x:Site n)(l:Fin 4)(a:Fin 3):
    actualOldSourceRowsMove432 (translation ν) f j (x,l,a)=
      spinSeam x ν*f j (advance x ν,l,a):=by
  classical
  unfold actualOldSourceRowsMove432 ActualOldOrderedWordMixed432.sourceRightMul432
  simp only [orderedMatrix,Equiv.symm_apply_apply]
  rw [Equiv.sum_comp (slotOrder n).symm]
  have hzero(i:Slot n)(hi:i≠(advance x ν,l,a)):
      (star (translation ν).basis.V) i (x,l,a)=0:=by
    rw [Matrix.star_apply]
    exact congrArg star (axesStep_slot ν x l a i hi)
  rw [Finset.sum_eq_single (advance x ν,l,a)]
  · change f j (advance x ν,l,a)*star ((axesStep ν).V (x,l,a) (advance x ν,l,a))=_
    rw [axesStep_block]
    simp [blockShift,advancePerm,Matrix.one_apply,spinSeam]
    ring
  · intro i _ hi
    rw [hzero i hi,mul_zero]
  · simp

theorem actualOldCurvatureTracePhysicalRowTranslate432(U:Config n)(ν:Fin 4)
    (x:Site n)(α:Fin 4)(i:Slot n):
    spinSeam i.1 ν*curvatureTraceRow U (advance x ν) α (advance i.1 ν,i.2)=
      spinSeam x ν*curvatureTraceRow (step ν U) x α i:=by
  rcases i with ⟨u,l,a⟩
  by_cases h:u=x
  · subst u
    rw [actualOldCurvatureTraceRowTranslate432]
  · have hne:advance u ν≠advance x ν:=(advancePerm ν).injective.ne h
    simp [curvatureTraceRow,h,hne]

theorem actualOldSupercurrentPhysicalRowTranslate432(U:Config n)(ν:Fin 4)
    (x:Site n)(μ α:Fin 4)(i:Slot n):
    spinSeam i.1 ν*supercurrentRow U (advance x ν) μ α (advance i.1 ν,i.2)=
      spinSeam x ν*supercurrentRow (step ν U) x μ α i:=by
  rcases i with ⟨u,l,a⟩
  by_cases h:u=x
  · subst u
    rw [actualOldSupercurrentRowTranslate432]
  · have hne:advance u ν≠advance x ν:=(advancePerm ν).injective.ne h
    simp [supercurrentRow,h,hne]

/-- Every ordered raw source occurrence chooses its own genuine
trace/current type and physical site. -/
abbrev ActualOldRawCurrentLabel432(n:ℕ):=Site n×(Option (Fin 4))×Fin 4

def actualOldRawCurrentRead432(U:Config n)(a:ActualOldRawCurrentLabel432 n):Slot n→ℂ:=
  match a.2.1 with
  | none=>curvatureTraceRow U a.1 a.2.2
  | some μ=>supercurrentRow U a.1 μ a.2.2

def actualOldRawCurrentWordRequest432(r:ActualU1FiniteRegulator){k:ℕ}
    (a:Fin k→ActualOldRawCurrentLabel432 r.geometry.n):ActualU1FiniteSourceRequest r where
  degree:=k
  rows:=fun U j=>actualOldRawCurrentRead432 U (a j)

def actualOldRawCurrentWordTranslatedRequest432(r:ActualU1FiniteRegulator){k:ℕ}
    (ν:Fin 4)(a:Fin k→ActualOldRawCurrentLabel432 r.geometry.n):ActualU1FiniteSourceRequest r where
  degree:=k
  rows:=fun U j i=>spinSeam (a j).1 ν*actualOldRawCurrentRead432 U (a j) i

theorem actualOldSharpRawCurrentWordTranslation432(r:ActualU1FiniteRegulator){k:ℕ}
    (ν:Fin 4)(a:Fin k→ActualOldRawCurrentLabel432 r.geometry.n)(η:ℝ)(z:ℂ):
    actualOldSharpComplexPhysicalFunctional432 r
      (actualOldRawCurrentWordTranslatedRequest432 r ν a) η z=
    actualOldSharpComplexPhysicalFunctional432 r
      (actualOldRawCurrentWordRequest432 r (fun j=>(advance (a j).1 ν,(a j).2))) η z:=by
  apply actualOldSharpComplexPhysicalFunctionalMove432 r _ _ η z (translation ν) rfl
  · intro U
    funext j i
    rcases i with ⟨x,l,b⟩
    simp only [actualOldRawCurrentWordRequest432,actualOldRawCurrentWordTranslatedRequest432,
      actualOldSourceRowsTranslateEntry432]
    cases h:(a j).2.1
    · simp only [actualOldRawCurrentRead432,h]
      exact (actualOldCurvatureTracePhysicalRowTranslate432 U ν (a j).1 (a j).2.2 (x,l,b)).symm
    · simp only [actualOldRawCurrentRead432,h]
      exact (actualOldSupercurrentPhysicalRowTranslate432 U ν (a j).1 _ (a j).2.2 (x,l,b)).symm
  · exact fun U=>actualOldSharpTranslatedCount432 η ν U

end
end XuGap
