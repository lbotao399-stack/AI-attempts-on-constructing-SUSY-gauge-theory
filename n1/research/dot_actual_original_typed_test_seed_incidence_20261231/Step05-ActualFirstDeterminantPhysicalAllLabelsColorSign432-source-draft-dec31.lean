import Step05ActualFirstDeterminantClosedWordColorSign432

/-! Exact same actual own-window columns including the exterior zero,
nonsymmetric defect and the symmetric covariance under physical
pi-color sign. All literal determinant labels individually preserved. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory XuGap.ActualPhysicalWindowResidual851
open scoped BigOperators Matrix
variable {G:Type}[Fintype G][DecidableEq G]

theorem actualFirstOwnWindowFullSign432 (s:G→ℝ)(hs:∀i,s i*s i=1)
    (A:Matrix G G ℝ)(hA:A.PosDef)(O:NativeWindowRoster G)(u:ℝ)(hu:0≤u):
    actualRtilde (actualFirstSignConj432 s A) O u=
      actualFirstSignConj432 s (actualRtilde A O u):=by
  ext j i
  have hPos:=actualLocalGramPosDef A hA O u hu i
  have hUnit:IsUnit (actualLocalGram A O u i).det:=
    (Matrix.isUnit_iff_isUnit_det _).mp hPos.isUnit
  unfold actualRtilde actualFirstSignConj432
  by_cases hj:j∈O.patch i
  · rw [dif_pos hj,dif_pos hj,actualFirstLocalGramSign432 s hs,
      actualFirstSignConjInverse432 (fun q:O.patch i=>s q.val)
        (fun q=>hs q.val) _ hUnit]
    rfl
  · simp [hj]

theorem actualFirstSignConjAdd432 (s:G→ℝ)(A B:Matrix G G ℝ):
    actualFirstSignConj432 s (A+B)=
      actualFirstSignConj432 s A+actualFirstSignConj432 s B:=by
  ext i j
  simp only [actualFirstSignConj432,Matrix.add_apply]
  ring

theorem actualFirstSignConjSub432 (s:G→ℝ)(A B:Matrix G G ℝ):
    actualFirstSignConj432 s (A-B)=
      actualFirstSignConj432 s A-actualFirstSignConj432 s B:=by
  ext i j
  simp only [actualFirstSignConj432,Matrix.sub_apply]
  ring

theorem actualFirstSignConjSmul432 (s:G→ℝ)(A:Matrix G G ℝ)(u:ℝ):
    actualFirstSignConj432 s (u • A)=u • actualFirstSignConj432 s A:=by
  ext i j
  simp only [actualFirstSignConj432,Matrix.smul_apply,smul_eq_mul]
  ring

theorem actualFirstSignConjTranspose432 (s:G→ℝ)(A:Matrix G G ℝ):
    actualFirstSignConj432 s Aᵀ=(actualFirstSignConj432 s A)ᵀ:=by
  ext i j
  simp only [actualFirstSignConj432,Matrix.transpose_apply]
  ring

theorem actualFirstWindowDefectFullSign432 (s:G→ℝ)(hs:∀i,s i*s i=1)
    (A:Matrix G G ℝ)(hA:A.PosDef)(O:NativeWindowRoster G)(u:ℝ)(hu:0≤u):
    actualDefect (actualFirstSignConj432 s A) O u=
      actualFirstSignConj432 s (actualDefect A O u):=by
  unfold actualDefect
  rw [actualFirstOwnWindowFullSign432 s hs A hA O u hu,
    actualFirstSignConjSub432,actualFirstSignConjOne432 s hs,
    ←actualFirstSignConjMul432 s hs,actualFirstSignConjAdd432,
    actualFirstSignConjSmul432,actualFirstSignConjOne432 s hs]

theorem actualFirstSymCovarianceFullSign432 (s:G→ℝ)(hs:∀i,s i*s i=1)
    (A:Matrix G G ℝ)(hA:A.PosDef)(O:NativeWindowRoster G):
    actualSymCovariance (actualFirstSignConj432 s A) O=
      actualFirstSignConj432 s (actualSymCovariance A O):=by
  unfold actualSymCovariance
  rw [actualFirstOwnWindowFullSign432 s hs A hA O 0 le_rfl,
    actualFirstSignConjSmul432,actualFirstSignConjAdd432,
    actualFirstSignConjTranspose432]

theorem actualFirstCovarianceDefectFullSign432 (s:G→ℝ)(hs:∀i,s i*s i=1)
    (A:Matrix G G ℝ)(hA:A.PosDef)(O:NativeWindowRoster G):
    actualFirstSignConj432 s A*actualSymCovariance (actualFirstSignConj432 s A) O-1=
      actualFirstSignConj432 s (A*actualSymCovariance A O-1):=by
  rw [actualFirstSymCovarianceFullSign432 s hs A hA O,
    actualFirstSignConjMul432 s hs,actualFirstSignConjSub432,
    actualFirstSignConjOne432 s hs]

theorem actualFirstDeterminantAllLabelsSign432 (s:G→ℝ)(hs:∀i,s i*s i=1)
    (A Aflat:Matrix G G ℝ)(hA:A.PosDef)(O Oflat:NativeWindowRoster G)
    (k:ActualFirstDeterminantLabel432 G):
    actualFirstDeterminantNegativeLog432 (actualFirstSignConj432 s A) Aflat O Oflat k=
      actualFirstDeterminantNegativeLog432 A Aflat O Oflat k:=by
  cases k with
  | localPair i=>exact actualFirstLocalPairColorSign432 s hs A Aflat hA O Oflat i
  | windowTail ref i x n w=>
    cases ref
    · simp only [actualFirstDeterminantNegativeLog432,Bool.false_eq_true,ite_false]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      exact actualFirstWindowResolventWord_sign432 s hs A O u i x n w
        (actualFirstOwnWindowFullSign432 s hs A hA O u (le_of_lt hu))
        (actualFirstWindowDefectFullSign432 s hs A hA O u (le_of_lt hu))
    · rfl
  | covarianceTail i n w=>
    simp only [actualFirstDeterminantNegativeLog432,actualFirstCovarianceDefectFullSign432 s hs A hA O,
      actualWindowOrderedClosedWord_sign432 s hs]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstDeterminantAllLabelsSign432
