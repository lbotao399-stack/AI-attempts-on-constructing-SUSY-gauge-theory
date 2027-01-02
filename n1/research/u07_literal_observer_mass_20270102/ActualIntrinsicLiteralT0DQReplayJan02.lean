import ActualCorrectedLiteralT0ReferenceJan02
import ActualOldNativeSameBorelSelectedDQReadLocal432
import ActualOldNativeLiteralT0Tags432
import ActualIntrinsicSelectedRowReadReplayJan02

/-! Actual literal T0 structural DQ support and protected DQ
numerical replay. The chosen Borel frame log table can differ
at two held fields; its update changes z only, so the actual
direct DQ read support is independent of z. Numerical equality
on a genuine selected protected row comes from the original
same-successful-predictor-germ theorem, not equality of the
whole Borel minimizer record at arbitrary Config. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeGroupedPathPrice851
open Filter
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (cutF:Paper.Lattice N)(V V':Config M.val)
variable (order:Site M.val→FrameOrder)
variable (hs:actualCorrectedLiteralCopiedFieldSeamJan02 (step:=step) cutF V)
variable (hs':actualCorrectedLiteralCopiedFieldSeamJan02 (step:=step) cutF V')
local notation "I"=>ActualOldNativeT0Label432 step.L step.J
local notation "H"=>ActualFirstSignedChannel432
local notation "T0"=>actualOldNativeAllChannelLiteralT0432 (N:=N)(M:=M)(step:=step)(hNM:=hNM) order
local notation "T"=>actualCorrectedLiteralT0ReferenceJan02 (hNM:=hNM) cutF V order hs
local notation "T'"=>actualCorrectedLiteralT0ReferenceJan02 (hNM:=hNM) cutF V' order hs'

/-- Exact same physical DQ route geometry on the literal
same base T0 and actual common frame-order tuple, for all
held fields. The Borel selected logs z are not read by the
structural complete route list. -/
theorem actualIntrinsicLiteralT0DQReadsReplayJan02(h:H)(e:Link M.val):
    T.physicalDQReads h e=T'.physicalDQReads h e:=by
  rfl

theorem actualIntrinsicLiteralT0ReferenceDQReadsReplayJan02(h:H)(e:Link M.val):
    T.referenceDQReads h e=T'.referenceDQReads h e:=by
  rfl

/-- All actual physical possible-row support is determined
by the literal stage and rooted T0 route geometry, not by
a varying held-field Borel minimizer. -/
theorem actualIntrinsicLiteralT0PotentialReplayJan02(R:ℕ)(a:ActualOldAllChannelInputRow432 N M):
    actualOldAffinePotentialPhysical432 T R a=actualOldAffinePotentialPhysical432 T' R a:=by
  rcases a with ⟨h,a⟩
  rcases a with f|b
  · rfl
  · rcases b with ⟨b,c⟩
    exact actualIntrinsicLiteralT0DQReadsReplayJan02 cutF V V' order hs hs' h b

variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA]
 [Fintype TagB][Nonempty TagB][DecidableEq TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (h:H)(axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "U"=>actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h
local notation "U'"=>actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V') h
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T0 h) axialDecode member decode δF δQ Cn
variable (e:Link M.val)(c:Fin 3)(q:ActualOldDirectCol432 N)
local notation "dir"=>actualOldDirectFrameInput432 N q
local notation "Ut" t=>actualOldPhysicalInsertedField432 U (t•dir)

/-- The full actual raw GoodBond support is contained in
the original protected MID read support provided every
actual raw member label is a literal offset member. This
is a genuine tag image receipt, not a consequence of the
one-sided decoder equation alone. Both raw root tests and
all pair-order tests are included before the straight line
part. -/
theorem actualIntrinsicGoodBondMIDIncludedJan02
    (hMemberImage:∀j:TagB,∃d:ActualFirstVariableOffsetChoice step.L step.J,
      member e j=(T0 h).member d):
    actualOldNativeRawGoodBondReads432 G e⊆T.referenceDQReads h e:=by
  classical
  let L0:Site N.val:=fineCenter step.L step.hL hNM e.1
  let R0:Site N.val:=fineCenter step.L step.hL hNM (advance e.1 e.2)
  let lift: I→LiftVector:=(T0 h).lift
  have siteRead(y:Site M.val):
      actualOldNativeRawGoodSiteReads432 G y⊆
        actualFrameAllOrderTestReads (fineCenter step.L step.hL hNM y) lift:=by
    intro l hl
    unfold actualOldNativeRawGoodSiteReads432 at hl
    rcases Finset.mem_union.mp hl with hp|hr
    · obtain ⟨⟨i,j,o⟩,_,hread⟩:=Finset.mem_biUnion.mp hp
      exact actualAllOrderPairLinkMem _ lift i j o l (List.mem_toFinset.mp hread)
    · obtain ⟨⟨i,o⟩,_,hread⟩:=Finset.mem_biUnion.mp hr
      have hz:canonicalRoute 0=[]:=by simp [canonicalRoute,axisRoute]
      have hroot:(G).site y ((G).root y)=fineCenter step.L step.hL hNM y:=by
        change endSigned _ (canonicalRoute ((T0 h).lift ((T0 h).r0)))=_
        rw [(T0 h).rootLift,hz]
        rfl
      change l∈(actualRouteReads ((G).site y ((G).root y))
        (actualOrderedLiftRoute o (lift i))).toFinset at hread
      rw [hroot] at hread
      unfold actualFrameAllOrderTestReads actualAllOrderPreliminaryReads
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨o,Finset.mem_univ _,hread⟩⟩)
  intro l hl
  change l∈actualFirstProtectedCompleteMidReads432 L0 R0 lift step.L step.J e.2
  unfold actualFirstProtectedCompleteMidReads432 actualOldNativeRawGoodBondReads432 at *
  rcases Finset.mem_union.mp hl with hs|hb
  · apply Finset.mem_union_left
    rcases Finset.mem_union.mp hs with hL|hR
    · exact Finset.mem_union_left _ (siteRead e.1 hL)
    · exact Finset.mem_union_right _ (siteRead (advance e.1 e.2) hR)
  · obtain ⟨j,_,hj⟩:=Finset.mem_biUnion.mp hb
    obtain ⟨d,hd⟩:=hMemberImage j
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨d,Finset.mem_univ _,?_⟩
    change l∈(actualRouteReads (endSigned L0 (canonicalRoute (lift (member e j))))
      (List.replicate step.L (.inl e.2))).toFinset at hj
    rw [hd,(T0 h).memberLift d] at hj
    exact hj

/-- The actual literal T0 bond tag is the image subtype,
so the precise fresh master tag receipt discharges the
member-image condition, without a new surjectivity axiom. -/
theorem actualIntrinsicLiteralBondMemberImageJan02
    (hB:TagB=ActualOldNativeT0BondTag432 step.L step.J)
    (hmember:∀j:TagB,member e j=(cast hB j).val):
    ∀j:TagB,∃d:ActualFirstVariableOffsetChoice step.L step.J,
      member e j=(T0 h).member d:=by
  intro j
  obtain ⟨d,hd⟩:=(cast hB j).property
  refine ⟨d,?_⟩
  rw [hmember j,←hd]
  rfl

/-- Actual original successful raw predictor value equality;
complete physical read support includes the whole test
branch. The target successful branch is transported using
the same original GoodBond predicate. -/
theorem actualIntrinsicSelectedRawPredictorValueReplayJan02
    (hGood:rawSiteOK432 G U e.1∧rawSiteOK432 G U (advance e.1 e.2)∧rawBondOK432 G U a e)
    (hread:∀l∈actualOldNativeRawGoodBondReads432 G e,U l=U' l):
    rawPredictor432 G U a b hδQ e=rawPredictor432 G U' a b hδQ e:=by
  have hGood':=actualOldNativeRawGoodBondTestReadLocal432 G U U' a e hread hGood
  exact actualOldNativeRawSuccessfulBondReadLocal432 G U U' a b hδQ e
    hGood.1 hGood.2.1 hGood'.1 hGood'.2.1 hGood.2.2 hGood'.2.2
    (fun y hy i j o l hl=>hread l (actualOldNativeRawGoodBondPairReads432 G e y hy i j o l hl))
    (fun j l hl=>hread l (actualOldNativeRawGoodBondLineReads432 G e j l hl))

/-- Exact actual physical read support implies all signed
copied raw GoodBond operands agree, including reversed
stored representatives. -/
theorem actualIntrinsicGoodBondFromPhysicalMIDJan02
    (hMemberImage:∀j:TagB,∃d:ActualFirstVariableOffsetChoice step.L step.J,
      member e j=(T0 h).member d)
    (hphysical:∀l∈T.physicalDQReads h e,
      actualOldOrdinaryCopiedField432 N step.L V l=
      actualOldOrdinaryCopiedField432 N step.L V' l):
    ∀l∈actualOldNativeRawGoodBondReads432 G e,U l=U' l:=by
  intro l hl
  rw [←hs h,←hs' h]
  apply actualOldCopiedSignedReadEq432 h l
  apply hphysical
  exact Finset.mem_image.mpr ⟨l,
    actualIntrinsicGoodBondMIDIncludedJan02 cutF V order hs h axialDecode member decode
      δF δQ Cn e hMemberImage hl,rfl⟩

/-- The identity-channel physical MID copied packet is
exactly the actual fresh raw Qcopy value source on the
protected selected noise bond. The documented failed
fallback is not replaced or differentiated. -/
theorem actualIntrinsicFreshQcopyFromMIDJan02
    (hid:h=actualFirstIdentityChannel432)
    (hMemberImage:∀j:TagB,∃d:ActualFirstVariableOffsetChoice step.L step.J,
      member e j=(T0 h).member d)
    (hphysical:∀l∈T.physicalDQReads h e,
      actualOldOrdinaryCopiedField432 N step.L V l=
      actualOldOrdinaryCopiedField432 N step.L V' l)
    (hGood:rawSiteOK432 G U e.1∧rawSiteOK432 G U (advance e.1 e.2)∧rawBondOK432 G U a e):
    rawPredictor432 G (centeredReplica (n:=N.val) step.L V) a b hδQ e=
      rawPredictor432 G (centeredReplica (n:=N.val) step.L V') a b hδQ e:=by
  have hread:=actualIntrinsicGoodBondFromPhysicalMIDJan02 cutF V V' order hs hs' h
    axialDecode member decode δF δQ Cn e hMemberImage hphysical
  have hr:=actualIntrinsicSelectedRawPredictorValueReplayJan02 (hNM:=hNM)
    V V' order h axialDecode member decode δF δQ Cn a b hδQ e hGood hread
  subst h
  simpa only [actualOldNativeAffineSignedFieldIdentity432] using hr

/-- Literal original selected reference DQ value from true
complete physical protected successful-bond reads. The
actual signed channel tag/offset decoder and successful
germ are original source receipts. The target germ follows
by local agreement and the actual original GoodBond test,
not by globally protected held fields. -/
theorem actualIntrinsicLiteralSelectedReferenceDQReplayJan02
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hmem:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=(T0 h).member d)
    (hGood:∀ᶠ t:ℝ in 𝓝 0,rawSiteOK432 G (Ut t) e.1∧
      rawSiteOK432 G (Ut t) (advance e.1 e.2)∧rawBondOK432 G (Ut t) a e)
    (hread:∀l∈actualOldNativeRawGoodBondReads432 G e,U l=U' l):
    T.referenceDQ h e c q=T'.referenceDQ h e c q:=by
  have h0:=actualOldNativeSameBorelSelectedDQCompleteReadLocal432 (hNM:=hNM) (T0 h)
    axialDecode member decode δF δQ Cn U U' q a b hδQ e c hδ hsmall hmem hGood hread
  unfold ActualOldOrdinarySharedReferenceTable432.referenceDQ ActualOldOrdinarySharedReferenceTable432.bond
  rw [hs h,hs' h]
  exact h0

/-- The actual signed physical input color conversion is
performed once at the stored physical column. In particular
the negative-channel factor depends on the actual copied
physical link, not the arbitrary exposed Qcopy. -/
theorem actualIntrinsicLiteralPhysicalDQReplayJan02
    (hcopy:actualOldOrdinaryCopiedField432 N step.L V q.1=
      actualOldOrdinaryCopiedField432 N step.L V' q.1)
    (hRef:∀d:Fin 3,
      T.referenceDQ h e c (actualOldOrdinarySignedNativeStoredInv432 cutF h q.1,d)=
      T'.referenceDQ h e c (actualOldOrdinarySignedNativeStoredInv432 cutF h q.1,d)):
    T.physicalDQ h e c q=T'.physicalDQ h e c q:=by
  unfold ActualOldOrdinarySharedReferenceTable432.physicalDQ actualOldOrdinaryPhysicalColumn432
  apply Finset.sum_congr rfl
  intro d _
  rw [hRef d]
  unfold actualOldOrdinarySignedInputColor432
  rw [hcopy]

/-- Complete protected physical DQ source replay. Each of
the three original signed reference color strikes uses
its actual protected germ; all share the same complete
physical MID copied read and the one copied input color
conversion. No equality of whole Borel z records. -/
theorem actualIntrinsicLiteralPhysicalDQFromMIDJan02
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hmem:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=(T0 h).member d)
    (hMemberImage:∀j:TagB,∃d:ActualFirstVariableOffsetChoice step.L step.J,
      member e j=(T0 h).member d)
    (hGood:∀d:Fin 3,∀ᶠ t:ℝ in 𝓝 0,
      let qd:ActualOldDirectCol432 N:=(actualOldOrdinarySignedNativeStoredInv432 cutF h q.1,d)
      let Ud:=actualOldPhysicalInsertedField432 U (t•actualOldDirectFrameInput432 N qd)
      rawSiteOK432 G Ud e.1∧rawSiteOK432 G Ud (advance e.1 e.2)∧rawBondOK432 G Ud a e)
    (hphysical:∀l∈T.physicalDQReads h e,
      actualOldOrdinaryCopiedField432 N step.L V l=
      actualOldOrdinaryCopiedField432 N step.L V' l)
    (hcopy:actualOldOrdinaryCopiedField432 N step.L V q.1=
      actualOldOrdinaryCopiedField432 N step.L V' q.1):
    T.physicalDQ h e c q=T'.physicalDQ h e c q:=by
  apply actualIntrinsicLiteralPhysicalDQReplayJan02 cutF V V' order hs hs' h e c q hcopy
  intro d
  exact actualIntrinsicLiteralSelectedReferenceDQReplayJan02 cutF V V' order hs hs'
    h axialDecode member decode δF δQ Cn a b hδQ e c
    (actualOldOrdinarySignedNativeStoredInv432 cutF h q.1,d)
    hδ hsmall hmem (hGood d)
    (actualIntrinsicGoodBondFromPhysicalMIDJan02 cutF V V' order hs hs' h axialDecode member decode
      δF δQ Cn e hMemberImage hphysical)

end
end Step17Source.Occupied.Marked
