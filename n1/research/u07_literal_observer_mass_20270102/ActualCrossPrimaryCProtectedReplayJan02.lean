import ActualCProtectedOuterHeldJan02
import OriginalActualNativeGroupedPathPrice851

/-! Cross-primary replay of the literal protected C worker.
Actual fixed root/path hull and whole numerical argument list,
full coarse held route reads and actual fine held vectors
(all colors) agree. No equality of unqueried coarse fields
or any new fit. Source candidate. -/
namespace Step17Source.Occupied.ExplicitRawC234Jan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeSignedPathStokes948
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualReplicaParent851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I I' R:Type*}[Fintype I][Fintype I'][DecidableEq I][DecidableEq I'][Fintype R]
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)
variable (A':ActualOrdinaryHeldPhysicalCoordinates N I' R)
variable (h:ActualOldOccupiedShortAxialHull432 N M)(L:ℕ)
variable (V V':Config M.val)(z:A.used→ℝ)(z':A'.used→ℝ)
variable (hV:∀e∈actualCOuterCoarseReads h L,V e=V' e)
variable (ha:∀e∈h.fine,∀c,actualCOuterHeldA A z (e,c)=actualCOuterHeldA A' z' (e,c))

theorem actualCrossCOuterFrameJan02(x:Site M.val)(hx:x∈actualCOuterFrameSites h L):
    actualCOuterFrame h V x=actualCOuterFrame h V' x:=by
  unfold actualCOuterFrame
  apply actualTransportReads V V' h.anchor (h.route x)
  intro e he
  exact hV e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨x,hx,List.mem_toFinset.mpr he⟩))

theorem actualCrossCOuterCoarseGroupJan02(e:Link M.val)(he:e∈h.coarse):
    actualCOuterCoarseGroup h V e=actualCOuterCoarseGroup h V' e:=by
  have h0:e.1∈actualCOuterFrameSites h L:=Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨e,he,by simp⟩)
  have h1:advance e.1 e.2∈actualCOuterFrameSites h L:=Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨e,he,by simp⟩)
  unfold actualCOuterCoarseGroup
  rw [actualCrossCOuterFrameJan02 h L V V' hV e.1 h0,
    actualCrossCOuterFrameJan02 h L V V' hV _ h1,hV e (Finset.mem_union_left _ he)]

theorem actualCrossCOuterCoarseLogJan02(e:Link M.val)(he:e∈h.coarse):
    actualCOuterCoarseLog h V e=actualCOuterCoarseLog h V' e:=by
  unfold actualCOuterCoarseLog
  rw [actualCrossCOuterCoarseGroupJan02 h L V V' hV e he]

theorem actualCrossCOuterFineAJan02(e:Link N.val)(he:e∈h.fine)(c:Fin 3):
    actualCOuterRotatedFineA A h L V z e c=actualCOuterRotatedFineA A' h L V' z' e c:=by
  unfold actualCOuterRotatedFineA
  apply Finset.sum_congr rfl
  intro d _
  rw [ha e he d,actualCrossCOuterFrameJan02 h L V V' hV _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,he,rfl⟩))]

/-- Gate must compare before any totalized logarithm can be
used; an apparent zero value at -I is not chart eligibility. -/
theorem actualCrossCOuterPositiveGateJan02:
    actualCOuterCoarseChartOK h V=actualCOuterCoarseChartOK h V':=by
  classical
  unfold actualCOuterCoarseChartOK
  congr 1
  ext
  constructor
  · intro hp e he
    rw [←actualCrossCOuterCoarseGroupJan02 h L V V' hV e he]
    exact hp e he
  · intro hp e he
    rw [actualCrossCOuterCoarseGroupJan02 h L V V' hV e he]
    exact hp e he

theorem actualCrossCOuterProfileJan02
    (args:List (ActualOldOccupiedOuterArgument432 N M))
    (hc:∀e,.coarse e∈args→e∈h.coarse)
    (hf:∀e,.fine e∈args→e∈h.fine)(χ:ℝ→ℝ)(rout:ℝ):
    actualCOuterProductDirect A h L V args χ rout z=
      actualCOuterProductDirect A' h L V' args χ rout z':=by
  unfold actualCOuterProductDirect
  rw [actualCrossCOuterPositiveGateJan02 h L V V' hV]
  split
  · apply congrArg List.prod
    apply List.map_congr_left
    intro b hb
    unfold actualCOuterArgumentNorm
    congr 3
    apply Finset.sum_congr rfl
    intro c _
    cases b with
    | coarse e=>rw [actualCOuterArgumentValue,actualCOuterArgumentValue,
        actualCrossCOuterCoarseLogJan02 h L V V' hV e (hc e hb)]
    | fine e=>rw [actualCOuterArgumentValue,actualCOuterArgumentValue,
        actualCrossCOuterFineAJan02 A A' h L V V' z z' hV ha e (hf e hb) c]
  · rfl

/-- The artificial radial fill is exactly same everywhere
because outside its true numerical hull it is unit. This
does not identify the full real physical coarse or fine
configurations outside the held read registry. -/
theorem actualCrossCOuterFilledCoarseJan02:
    actualCOuterFilledCoarse h V=actualCOuterFilledCoarse h V':=by
  funext e
  unfold actualCOuterFilledCoarse
  by_cases he:e∈h.coarse
  · simp [he,actualCrossCOuterCoarseLogJan02 h L V V' hV e he]
  · simp [he]

theorem actualCrossCOuterFilledFineJan02:
    actualCOuterFilledFine A h L V z=actualCOuterFilledFine A' h L V' z':=by
  funext e
  unfold actualCOuterFilledFine
  rw [actualCrossCOuterFilledCoarseJan02 h L V V' hV]
  congr 1
  apply congrArg actualFrameExpGroup
  funext c
  by_cases he:e∈h.fine
  · simp [he,actualCrossCOuterFineAJan02 A A' h L V V' z z' hV ha e he c]
  · simp [he]

/-- Actual original fresh protected C2/C3/C4 source, one
profile argument list, same beta and original cut. The whole
filled numerical argument is equal, not a different selected
physical branch. The protected-worker zero branch is exact. -/
theorem actualCrossCProtectedFreshReplayJan02(R0:ActualCScalarRecord N)(β:ℂ)
    (χout:ℝ→ℝ)(rout:ℝ)(hcut:A.cut=A'.cut):
    actualCProtectedShortExponent A h L V R0 β (actualCFreshProtectedProfileArgs A h) χout rout z=
      actualCProtectedShortExponent A' h L V' R0 β (actualCFreshProtectedProfileArgs A' h) χout rout z':=by
  unfold actualCProtectedShortExponent
  have hp:=actualCrossCOuterProfileJan02 A A' h L V V' z z' hV ha
    (actualCFreshOuterArguments h) (fun e he=>by simpa [actualCFreshOuterArguments] using he)
    (fun e he=>by simpa [actualCFreshOuterArguments] using he) χout rout
  have hf:=actualCrossCOuterFilledFineJan02 A A' h L V V' z z' hV ha
  simp only [actualCFreshProtectedProfileArgs]
  rw [hp,hf,hcut]

end
end Step17Source.Occupied.ExplicitRawC234Jan02
