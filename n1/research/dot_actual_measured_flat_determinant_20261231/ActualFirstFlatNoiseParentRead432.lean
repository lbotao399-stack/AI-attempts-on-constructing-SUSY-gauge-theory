import ActualFirstFlatSignedFinalRoot432
import ActualFirstFlatSignedRouteReads432
import ActualFirstFlatParentActive432
import ActualFirstRecordHardReadRootPaths432
import OriginalActualNativeGroupedPathPrice851

/-! Literal actual B parent centered ordered sample and both hard
halves. The straight connector exists in the original potential,
including repeated ordered offset choices; signed image remains
a true physical path between two mapped final roots. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairCompatiblePair851
open scoped BigOperators
variable (N:ℕ+)

def actualFirstCenteredJChoice432 (L J:ℕ)(hL:0<L):
    ActualFirstVariableOffsetChoice L J:=
  fun _ _=>⟨(L-1)/2,by omega⟩

theorem actualFirstCenteredJChoiceZero432 (L J:ℕ)(hL:0<L):
    actualFirstVariableOffset L J (actualFirstCenteredJChoice432 L J hL)=0:=by
  funext i
  simp [actualFirstVariableOffset,actualFirstCenteredJChoice432]

/-- Every actual MID stored link of the straight zero-offset
connector is in the genuine complete reference potential. -/
theorem actualFirstCenterConnectorMidReads432
    {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(hL:0<L)
    (cutN:Paper.Lattice N)(e:Link N.val)
    (he:e∈actualRouteReads D.rootL (List.replicate L (.inl D.axis))):
    (siteEquiv N cutN e.1,e.2)∈actualFirstPredictorMidPhysicalReads432 N cutN
      D.rootL D.rootR D.lift
      (actualFirstReferenceConnectorReads432 N D.rootL L J D.axis):=by
  unfold actualFirstPredictorMidPhysicalReads432
  apply Finset.mem_image.mpr
  refine ⟨e,?_,rfl⟩
  apply Finset.mem_union_right
  unfold actualFirstReferenceConnectorReads432
  apply Finset.mem_biUnion.mpr
  refine ⟨actualFirstCenteredJChoice432 L J hL,Finset.mem_univ _,?_⟩
  rw [actualFirstCenteredJChoiceZero432,show canonicalRoute 0=[] by simp [canonicalRoute,axisRoute]]
  exact List.mem_toFinset.mpr he

/-- Exact positive doubled raw hard straight path reads: every
physical fine stored link is one of the true two halves of a
native MID connector read. This is an ordered-path induction. -/
theorem actualFirstHardStraightReadWitness432
    (cutN:Paper.Lattice N)(x:Site N.val)(i:Fin 4)(k:ℕ)
    (e:FineLink N)
    (he:e∈actualOccupiedPaperReadList (Paper.fineSite (siteEquiv N cutN x))
      (List.replicate (2*k) (.inl i))):
    ∃l:Link N.val,l∈actualRouteReads x (List.replicate k (.inl i)) ∧
      (e=firstLink N (siteEquiv N cutN l.1,l.2)∨
       e=secondLink N (siteEquiv N cutN l.1,l.2)):=by
  induction k generalizing x with
  | zero=>simp [actualOccupiedPaperReadList] at he
  | succ k ih=>
    have hlen:2*(k+1)=2*k+1+1:=by omega
    rw [hlen,List.replicate_succ,List.replicate_succ] at he
    simp only [actualOccupiedPaperReadList,actualOccupiedPaperPositiveRead,
      actualOccupiedPaperEnd,List.mem_cons] at he
    rcases he with h0|h1|ht
    · exact ⟨(x,i),by simp [actualRouteReads,stepStoredLink],
        Or.inl h0⟩
    · exact ⟨(x,i),by simp [actualRouteReads,stepStoredLink],
        Or.inr h1⟩
    · have hs:Paper.fineSite (siteEquiv N cutN (advance x i))=
          Paper.fineSite (siteEquiv N cutN x)+Paper.unitStep i+Paper.unitStep i:=by
        rw [advance_equal,Paper.site_twice]
      rw [←hs] at ht
      obtain ⟨l,hl,hr⟩:=ih (advance x i) ht
      exact ⟨l,by simp [actualRouteReads,stepStoredLink,stepEnd,hl],hr⟩

theorem actualFirstCenterConnectorFineReads432
    {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(hL:0<L)
    (cutN:Paper.Lattice N)(e:FineLink N)
    (he:e∈actualOccupiedPaperReadList (Paper.fineSite (siteEquiv N cutN D.rootL))
      (List.replicate (2*L) (.inl D.axis))):
    e∈actualFirstReferenceNoisePotential432 N cutN D.rootL D.rootR D.lift L J D.axis:=by
  obtain ⟨l,hl,hr⟩:=actualFirstHardStraightReadWitness432 N cutN D.rootL D.axis L e he
  have hm:=actualFirstCenterConnectorMidReads432 N D hL cutN l hl
  rcases hr with h|h
  · rw [h]
    exact actualFirstNoisePotential_first432 N _ _ hm
  · rw [h]
    exact actualFirstNoisePotential_second432 N _ _ hm

/-- True hard-expanded connector ends at actual right root. -/
theorem actualFirstHardLiftReplicate432 (k:ℕ)(s:Step):
    actualHardLiftRoute432 (List.replicate k s)=List.replicate (2*k) s:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    have hlen:2*(k+1)=2*k+1+1:=by omega
    rw [hlen,List.replicate_succ,List.replicate_succ,List.replicate_succ]
    simp [actualHardLiftRoute432,←ih]

theorem actualFirstCenterConnectorFineEnd432
    {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (cutN:Paper.Lattice N):
    actualOccupiedPaperRouteEnd (Paper.fineSite (siteEquiv N cutN D.rootL))
      (List.replicate (2*L) (.inl D.axis))=Paper.fineSite (siteEquiv N cutN D.rootR):=by
  rw [←actualFirstHardLiftReplicate432,←actualHardFineSiteRoute432,
    ←actualReferenceNativeSiteRoute432,D.rootSpacing]

/-- All signed physical connector reads lie in literal signed
reference potential. No need equivariance of the fixed parent
at even boundary sites. -/
theorem actualFirstSignedCenterConnectorFineReads432
    {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(hL:0<L)
    (cutN center:Paper.Lattice N)(h:ActualFirstSignedChannel432)(e:FineLink N)
    (he:e∈actualOccupiedPaperReadList
      (actualFirstSignedFineSiteAt432 N h center (Paper.fineSite (siteEquiv N cutN D.rootL)))
      (List.replicate (2*L) (actualFirstSignedRouteStep432 h (.inl D.axis)))):
    e∈actualFirstSignedPotentialAt432 N h center
      (actualFirstReferenceNoisePotential432 N cutN D.rootL D.rootR D.lift L J D.axis):=by
  rw [←List.map_replicate,←actualFirstSignedPhysicalRouteReads432] at he
  rcases List.mem_map.mp he with ⟨d,hd,hde⟩
  unfold actualFirstSignedPotentialAt432
  exact Finset.mem_image.mpr ⟨d,actualFirstCenterConnectorFineReads432 N D hL cutN d hd,hde⟩

/-- Positive native coarse advance has different endpoints on
the actual admitted output period M>=2. -/
theorem actualFirstNativeCoarseAdvanceNe432 (M:ℕ+)(hM:1<M.val)
    (y:Site M.val)(i:Fin 4):advance y i≠y:=by
  intro h
  have hg:=advance_equal M 0 y i
  rw [h] at hg
  have he:(siteEquiv M 0 y) i=(siteEquiv M 0 y) i+1:=by
    simpa [Paper.unitStep,Pi.add_apply] using congrFun hg i
  have hz:(1:ZMod M.val)=0:=by
    exact add_left_cancel (he.symm.trans (add_zero _).symm)
  letI:Fact (1<M.val):=⟨hM⟩
  have hv:=congrArg ZMod.val hz
  simp [ZMod.val_one] at hv

open XuGap.ActualReplicaParent851
open XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
open XuGap.ActualGeneratedSeedGeometry851

variable (M:ℕ+)
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
section ActualB
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
  (cutN:Paper.Lattice N)(Ucopy:Paper.GaugeField (N*2))
  (D:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN (cutN+1) Ucopy)

/-- Actual same-tag flat B parent: one true centered ordered J
choice gives a physical hard-expanded signed connector between
two distinct fixed final roots. It cannot consist entirely of
the genuine physical tree links. hRead and hCross paid. -/
theorem actualFirstFlatNoiseParentSelectedActual432
    (hM:1<M.val)(r:ℝ)(T:ActualStationaryPaperTree (N*2))
    (hT:ActualPermittedTreePrefix432 T)
    (hTree:ActualFirstHardTreeParentReceipt432 (M:=M) step.L cutN T)
    (h:ActualFirstSignedChannel432)(b:RegisteredBond M.val):
    actualCompoundSelectedRow N M step.L (actualFirstEmptySeeds432 M) cutN r
      (actualFirstFlatTreeMask432 N T)
      (actualFirstSignedNoiseParentPotential432 N M (cutN+1)
        (actualFirstMeasuredReferencePotentialB432 N M D) h) b=true:=by
  let d:=D.data h b
  let x:=actualFirstSignedFineSiteAt432 N h (cutN+1)
    (Paper.fineSite (siteEquiv N cutN d.rootL))
  let y:=actualFirstSignedFineSiteAt432 N h (cutN+1)
    (Paper.fineSite (siteEquiv N cutN d.rootR))
  let s:=actualFirstSignedRouteStep432 h (.inl d.axis)
  have hr:∀e∈actualOccupiedPaperReadList x (List.replicate (2*step.L) s),
      e∈actualFirstSignedNoiseParentPotential432 N M (cutN+1)
        (actualFirstMeasuredReferencePotentialB432 N M D) h b:=
    fun e he=>actualFirstSignedCenterConnectorFineReads432 N d step.hL cutN (cutN+1) h e he
  have hend:actualOccupiedPaperRouteEnd x (List.replicate (2*step.L) s)=y:=by
    dsimp [x,y,s]
    rw [←List.map_replicate,←actualFirstSignedPhysicalRouteEnd432,
      actualFirstCenterConnectorFineEnd432]
  have hxgrid:∃u:Paper.Lattice M,x=actualFirstRawHardCoarseRoot432 step.L cutN u:=by
    dsimp [x,d]
    rw [D.rootL]
    exact actualFirstSignedNativeRootOnPhysicalGrid432 N M step.L step.hL hNM cutN h b.1
  have hygrid:∃u:Paper.Lattice M,y=actualFirstRawHardCoarseRoot432 step.L cutN u:=by
    dsimp [y,d]
    rw [D.rootR]
    exact actualFirstSignedNativeRootOnPhysicalGrid432 N M step.L step.hL hNM cutN h
      (advance b.1 b.2)
  have hx:T.root x=x:=by
    rcases hxgrid with ⟨z,hz⟩
    rw [hz]
    exact actualFirstPhysicalGridRootFixed432 N M step.L step.hL hNM cutN T hTree z
  have hy:T.root y=y:=by
    rcases hygrid with ⟨z,hz⟩
    rw [hz]
    exact actualFirstPhysicalGridRootFixed432 N M step.L step.hL hNM cutN T hTree z
  have hne:y≠x:=by
    intro he
    have he':Paper.fineSite (siteEquiv N cutN d.rootR)=
        Paper.fineSite (siteEquiv N cutN d.rootL):=by
      have h' := congrArg (actualFirstSignedFineSiteAtInv432 N h (cutN+1)) he
      simpa [y,x,actualFirstSignedFineSiteAtInv_left432] using h'
    have hn:d.rootR=d.rootL:=by
      apply (siteEquiv N cutN).injective
      have h':=congrArg (hardMidParent N) he'
      simpa [hardMidParent_fineSite] using h'
    dsimp [d] at hn
    rw [D.rootR,D.rootL] at hn
    have hcoarse:=congrArg (physicalParent step.L) hn
    rw [fineCenterParent,fineCenterParent] at hcoarse
    exact actualFirstNativeCoarseAdvanceNe432 M hM b.1 b.2 hcoarse
  have hc:T.root (actualOccupiedPaperRouteEnd x (List.replicate (2*step.L) s))≠T.root x:=by
    rw [hend,hx,hy]
    exact hne
  cases hs:h.2 d.axis
  · exact actualFirstFlatNoiseParentSelected432 N M step.L cutN r T hT _ b x
      (h.1 d.axis) false (by simpa [s,actualFirstSignedRouteStep432,hs] using hr)
      (by simpa [s,actualFirstSignedRouteStep432,hs] using hc)
  · exact actualFirstFlatNoiseParentSelected432 N M step.L cutN r T hT _ b x
      (h.1 d.axis) true (by simpa [s,actualFirstSignedRouteStep432,hs] using hr)
      (by simpa [s,actualFirstSignedRouteStep432,hs] using hc)

end ActualB
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstCenterConnectorFineReads432
#print axioms Step17Source.Occupied.HardTwo.actualFirstCenterConnectorFineEnd432
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedCenterConnectorFineReads432
