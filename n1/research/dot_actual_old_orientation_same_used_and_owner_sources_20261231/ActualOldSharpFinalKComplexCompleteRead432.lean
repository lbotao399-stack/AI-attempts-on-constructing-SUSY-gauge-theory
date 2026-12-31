import ActualOldSharpFinalKComplexCircleDerivative432
import ActualOldCompleteRawMarkReadEq432
import ActualU01SharpPhysicalFailureBorel432

/-! Complete physical read support of the new external
sharp marker on each original final merged K. All
potential actual collar face links retained, not just
numerically failed faces. No global flag equality for
arbitrary post-default reverse charts is asserted. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{K:Type}[DecidableEq K]
variable (D:ActualOldStartupFlagGeometry432 (n:=n))
variable (R:ActualOldMergedSelectedKRoster432 D K)

def actualOldSharpFinalKCompleteFaceReads432(i:K):Finset (Link n):=
  (actualOldMergedKCollarRoster432 D (R.members i)).biUnion
    (fun p=>(actualOldPlaquetteRead p).toFinset)

theorem actualOldSharpFinalKFailedSetReadEq432(η:ℝ)(U V:Config n)(i:K)
    (h:∀e∈actualOldSharpFinalKCompleteFaceReads432 D R i,U e=V e):
    actualOldSharpFinalKMarkedFaces432 D R η U i=
      actualOldSharpFinalKMarkedFaces432 D R η V i:=by
  ext p
  unfold actualOldSharpFinalKMarkedFaces432
  simp only [Finset.mem_filter]
  constructor
  · intro hp
    refine ⟨hp.1,?_⟩
    have he:=actualOldPlaquetteReadEq432 U V p (fun e he=>h e
      (Finset.mem_biUnion.mpr ⟨p,hp.1,List.mem_toFinset.mpr he⟩))
    simpa [actualOldStartupFailed432,←he] using hp.2
  · intro hp
    have he:=actualOldPlaquetteReadEq432 U V p (fun e he=>h e
      (Finset.mem_biUnion.mpr ⟨p,hp.1,List.mem_toFinset.mpr he⟩))
    exact ⟨hp.1,by simpa [actualOldStartupFailed432,he] using hp.2⟩

theorem actualOldSharpFinalKComplexReadEq432(η:ℝ)(z:ℂ)(U V:Config n)(i:K)
    (h:∀e∈actualOldSharpFinalKCompleteFaceReads432 D R i,U e=V e):
    actualOldSharpComplexFinalKScalar432 D R η z U i=
      actualOldSharpComplexFinalKScalar432 D R η z V i:=by
  rw [actualOldSharpComplexFinalKCount432,actualOldSharpComplexFinalKCount432,
    actualOldSharpFinalKFailedSetReadEq432 D R η U V i h]

theorem actualOldSharpFinalKComplexMarkedReadEq432(η:ℝ)(z:ℂ)(U V:Config n)(i:K)
    (p:OldPlaquetteIndex n)
    (h:∀e∈actualOldSharpFinalKCompleteFaceReads432 D R i,U e=V e):
    actualOldSharpComplexFinalKMarkedScalar432 D R η z U i p=
      actualOldSharpComplexFinalKMarkedScalar432 D R η z V i p:=by
  have he:=actualOldSharpFinalKFailedSetReadEq432 D R η U V i h
  by_cases hp:p∈actualOldSharpFinalKMarkedFaces432 D R η U i
  · rw [actualOldSharpComplexFinalKMarkedCount432 D R η z U i p hp,
      actualOldSharpComplexFinalKMarkedCount432 D R η z V i p (he ▸ hp),he]
  · have hp':p∉actualOldSharpFinalKMarkedFaces432 D R η V i:=by rw [←he];exact hp
    simp [actualOldSharpComplexFinalKMarkedScalar432,hp,hp']

/-- On the actual frozen/tree-held part of a selected reverse
record, the NEW external polynomial is unchanged by arbitrary
other Gaussian completion. The actual local seed/forest
registration proves that its full face reads are held; we do
not infer this merely from numerical p failure after sampling. -/
theorem actualOldSharpFinalKComplexHeldReadEq432
    (η:ℝ)(z:ℂ)(U V:Config n)(i:K)(held:Finset (Link n))
    (hHeld:actualOldSharpFinalKCompleteFaceReads432 D R i⊆held)
    (h:∀e∈held,U e=V e):
    actualOldSharpComplexFinalKScalar432 D R η z U i=
      actualOldSharpComplexFinalKScalar432 D R η z V i ∧
    ∀p:OldPlaquetteIndex n,
      actualOldSharpComplexFinalKMarkedScalar432 D R η z U i p=
      actualOldSharpComplexFinalKMarkedScalar432 D R η z V i p:=
  ⟨actualOldSharpFinalKComplexReadEq432 D R η z U V i (fun e he=>h e (hHeld he)),
    fun p=>actualOldSharpFinalKComplexMarkedReadEq432 D R η z U V i p
      (fun e he=>h e (hHeld he))⟩

end
end Step17Source.Occupied.Marked
