import ActualOldNativeMixedFourierDifference432

/-! Exact signed ordered path differences. Every negative step
contributes a minus sign and shifts the base to its positive
stored predecessor. This retains the actual original Step labels,
including repeated and interleaved orientations. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851

def actualOldSignedStepLift432 : Step→LiftVector
  | .inl μ=>actualOldPositiveStepLift432 μ
  | .inr μ=>-actualOldPositiveStepLift432 μ

def actualOldSignedStepAxis432 : Step→Fin 4
  | .inl μ=>μ
  | .inr μ=>μ

def actualOldSignedNegativeCount432 : List Step→ℕ
  | []=>0
  | .inl _::p=>actualOldSignedNegativeCount432 p
  | .inr _::p=>actualOldSignedNegativeCount432 p+1

def actualOldSignedNegativeShift432 : List Step→LiftVector
  | []=>0
  | .inl _::p=>actualOldSignedNegativeShift432 p
  | .inr μ::p=>actualOldSignedNegativeShift432 p-actualOldPositiveStepLift432 μ

theorem actualOldSignedPathPoint432(r:LiftVector)(p:List Step):
    actualOldPathPoint432 actualOldSignedStepLift432 r p=r+signedNet p:=by
  induction p with
  | nil=>funext j; simp [actualOldPathPoint432,signedNet]
  | cons μ p ih=>
    rw [actualOldPathPointCons432,ih]
    funext j
    cases μ <;> simp [actualOldSignedStepLift432,actualOldPositiveStepLift432,signedNet,List.count_cons,Pi.single_apply] <;>
      split <;> rename_i h <;> simp [h,eq_comm] <;> push_cast <;> ring

theorem actualOldSignedMixedDifference432(d:List Step)(f:LiftVector→ℝ)(r:LiftVector):
    actualOldPathOrderedDiff432 actualOldSignedStepLift432 d f r=
      (-1:ℝ)^actualOldSignedNegativeCount432 d*
      actualOldPathOrderedDiff432 actualOldPositiveStepLift432 (d.map actualOldSignedStepAxis432)
        f (r+actualOldSignedNegativeShift432 d):=by
  induction d generalizing r with
  | nil=>simp [actualOldPathOrderedDiff432,actualOldSignedNegativeCount432,actualOldSignedNegativeShift432]
  | cons μ d ih=>
    rw [actualOldPathOrderedDiff432,actualOldPathDiff432,ih,ih]
    cases μ with
    | inl i=>
      simp only [actualOldSignedStepLift432,actualOldSignedNegativeCount432,actualOldSignedNegativeShift432,
        List.map_cons,actualOldSignedStepAxis432,actualOldPathOrderedDiff432,actualOldPathDiff432]
      rw [show r+actualOldPositiveStepLift432 i+actualOldSignedNegativeShift432 d=
        r+actualOldSignedNegativeShift432 d+actualOldPositiveStepLift432 i by abel]
      ring
    | inr i=>
      simp only [actualOldSignedStepLift432,actualOldSignedNegativeCount432,actualOldSignedNegativeShift432,
        List.map_cons,actualOldSignedStepAxis432,actualOldPathOrderedDiff432,actualOldPathDiff432,pow_succ]
      rw [show r + -actualOldPositiveStepLift432 i + actualOldSignedNegativeShift432 d=
        r+(actualOldSignedNegativeShift432 d-actualOldPositiveStepLift432 i) by abel,
        show r+(actualOldSignedNegativeShift432 d-actualOldPositiveStepLift432 i)+actualOldPositiveStepLift432 i=
          r+actualOldSignedNegativeShift432 d by abel]
      ring

theorem actualOldSignedMixedAbsolute432(d:List Step)(f:LiftVector→ℝ)(r:LiftVector):
    |actualOldPathOrderedDiff432 actualOldSignedStepLift432 d f r|=
      |actualOldPathOrderedDiff432 actualOldPositiveStepLift432 (d.map actualOldSignedStepAxis432)
        f (r+actualOldSignedNegativeShift432 d)|:=by
  rw [actualOldSignedMixedDifference432,abs_mul,abs_pow]
  simp

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldSignedPathPoint432
#print axioms Step17Source.Occupied.Marked.actualOldSignedMixedDifference432
#print axioms Step17Source.Occupied.Marked.actualOldSignedMixedAbsolute432
