import ActualOldOrderedCompactMinRootChord432
import ActualOldNativeDirectFaceReadCore432
import ActualFrameExpFirstTangent432

/-! Actual complete protected based pair products are weak on
their own true signed physical read roster, not all raw field.
The actual zero-input group path is the original transport. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeQuaternionChord851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators Matrix
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldFramePathGroupAtZero432(U:Config n)(x:Site n)(p:List Step):
    actualFramePathGroup432 U 0 x p=signedTransport U x p:=by
  have h0:actualFrameExpGroup 0=(1:SU2):=by
    apply XuGap.ActualSU2HaarU01.mat_injective
    change fundamental (actualFrameExpGroup 0)=(1:Mat2)
    rw [actualFrameExpGroupMatrix,actualFrameExpAtZero432]
  have h0':actualFrameExpGroup (fun _=>0)=1:=h0
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    cases s <;> simp [actualFramePathGroup432,actualFrameStepGroup432,signedTransport,stepUnit,h0,h0',ih]

theorem actualOldNativeLocalPathChord432(U:Config n)(x:Site n)(p:List Step)(ε:ℝ)
    (h:∀e∈routeStoredLinks x p,chord (U e)≤ε):
    chord (signedTransport U x p)≤(p.length:ℝ)*ε:=by
  induction p generalizing x with
  | nil=>
    have h1:chord (1:SU2)=0:=by rw [←chordEuclidean,sub_self,norm_zero]
    simp [signedTransport,h1]
  | cons s p ih=>
    have hs:chord (stepUnit U x s)≤ε:=by
      have he:=h (routeStoredLink x s) (by simp [routeStoredLinks])
      cases s <;> simpa [stepUnit,routeStoredLink,chordInv] using he
    have hp:=ih (stepEnd x s) (fun e he=>h e (by simp [routeStoredLinks,he]))
    rw [signedTransport]
    refine (nativeChordMul _ _).trans ?_
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
theorem actualOldCompactBasedPairWeakReads432(U:Config n)(r:Site n)
    (lift:I→LiftVector)(σ:FrameOrder)(i j:I)(o:FrameOrder)(ε:ℝ)
    (h:∀e∈routeStoredLinks r (actualOrderedLiftRoute σ (lift i)) ++
      routeStoredLinks (endSigned r (canonicalRoute (lift i))) (actualOrderedLiftRoute o (lift j-lift i)) ++
      routeStoredLinks (endSigned r (actualOrderedLiftRoute σ (lift j)))
        (reverseGaugeRoute (actualOrderedLiftRoute σ (lift j))),chord (U e)≤ε):
    chord (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i j o)≤
      (((actualOrderedLiftRoute σ (lift i)).length:ℝ)+
        (actualOrderedLiftRoute o (lift j-lift i)).length+
        (reverseGaugeRoute (actualOrderedLiftRoute σ (lift j))).length)*ε:=by
  unfold actualOldOrderedCompactBasedPair432
  simp only [actualOldFramePathGroupAtZero432,actualOrderedFrameTable]
  have h1:=actualOldNativeLocalPathChord432 U r (actualOrderedLiftRoute σ (lift i)) ε
    (fun e he=>h e (by simp [he]))
  have h2:=actualOldNativeLocalPathChord432 U (endSigned r (canonicalRoute (lift i)))
    (actualOrderedLiftRoute o (lift j-lift i)) ε (fun e he=>h e (by simp [he]))
  have h3:=actualOldNativeLocalPathChord432 U (endSigned r (actualOrderedLiftRoute σ (lift j)))
    (reverseGaugeRoute (actualOrderedLiftRoute σ (lift j))) ε (fun e he=>h e (by simp [he]))
  refine (nativeChordMul _ _).trans ?_
  have hp:=nativeChordMul (signedTransport U r (actualOrderedLiftRoute σ (lift i)))
    (signedTransport U (endSigned r (canonicalRoute (lift i))) (actualOrderedLiftRoute o (lift j-lift i)))
  linarith
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactBasedPairWeakReads432
