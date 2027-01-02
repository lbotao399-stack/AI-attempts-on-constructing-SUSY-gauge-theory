import ActualCorrectedLiteralT0ReferenceJan02
import ActualOldNativeSameBorelSelectedDQReadLocal432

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
  XuGap.ActualNativeSignedRootedPredictor851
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

end
end Step17Source.Occupied.Marked
