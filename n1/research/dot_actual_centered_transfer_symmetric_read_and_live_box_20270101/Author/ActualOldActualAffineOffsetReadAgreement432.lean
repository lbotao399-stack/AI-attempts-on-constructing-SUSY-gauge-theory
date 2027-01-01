import ActualOldCopiedQbarMeanReadAgreement432

/-! Actual old copied affine offset numerical equality.
The old raw physical eAll−Mcarry read packet is evaluated on
literal copied Ubar and actual held V, with one physical
normalized copied Qbar. No moving raw Q replacement. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "Row" => ActualOldAllChannelInputRow432 N M
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V V':Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
  (T':ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V')
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(cutC:Paper.Lattice M)(R:ℕ)
local notation "U" => actualOldOrdinaryCopiedField432 N step.L V
local notation "U'" => actualOldOrdinaryCopiedField432 N step.L V'
local notation "Us" => fun h=>actualOldOrdinarySignedCopyNative432 step cutF V h
local notation "Us'" => fun h=>actualOldOrdinarySignedCopyNative432 step cutF V' h
local notation "W" => fun h=>actualOldOrdinarySignedNativeField432 M cutC V h
local notation "W'" => fun h=>actualOldOrdinarySignedNativeField432 M cutC V' h
local notation "Q" => fun h=>actualOldOrdinarySignedNativeField432 M cutC (actualOldCopiedPredictorTotal432 T) h
local notation "Q'" => fun h=>actualOldOrdinarySignedNativeField432 M cutC (actualOldCopiedPredictorTotal432 T') h
local notation "S" => actualOldDiagonalHistory432 steps

theorem actualOldActualAffineOffsetFieldReadEq432(a:Row)
    (hcopy:∀e∈(actualOldAffineOffsetRead432 (step:=step) (cutF:=cutF) cutC R v.tc v.rsel a).copied,U e=U' e)
    (hheld:∀e∈(actualOldAffineOffsetRead432 (step:=step) (cutF:=cutF) cutC R v.tc v.rsel a).held,V e=V' e)
    (hD:∀b∈(actualOldAffineOffsetRead432 (step:=step) (cutF:=cutF) cutC R v.tc v.rsel a).qbar,
      T.bond actualFirstIdentityChannel432 b=T'.bond actualFirstIdentityChannel432 b)
    (hQcopy:∀e∈actualOldAffineQbarCopiedReads432 T
      (actualOldAffineOffsetRead432 (step:=step) (cutF:=cutF) cutC R v.tc v.rsel a),U e=U' e):
    actualOldAllChannelRawOffsetTotal432 T steps row v V cutC R a=
      actualOldAllChannelRawOffsetTotal432 T' steps row v V' cutC R a:=by
  classical
  let P:=actualOldReadUnion432 (actualOldEAllRead432 R a.2)
    (actualOldPullRead432 step R v.tc v.rsel a.2)
  have hP:ActualOldPacketAgreement432 (Us a.1) (Us' a.1) (Us a.1) (Us' a.1)
      (W a.1) (W' a.1) (Q a.1) (Q' a.1) P:=by
    constructor
    · intro e he
      apply actualOldCopiedSignedReadEq432 a.1 e
      exact hcopy _ (Finset.mem_image.mpr ⟨e,Finset.mem_union_left _ he,rfl⟩)
    · intro e he
      apply actualOldCopiedSignedReadEq432 a.1 e
      exact hcopy _ (Finset.mem_image.mpr ⟨e,Finset.mem_union_right _ he,rfl⟩)
    · intro e he
      have hh:=hheld _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)
      rw [actualOldNativeSignedStoredValue432,actualOldNativeSignedStoredValue432,hh]
    · intro b hb
      let b0:=actualOldOrdinarySignedNativeStored432 cutC a.1 b
      have hb0:b0∈(actualOldAffineOffsetRead432 (step:=step) (cutF:=cutF) cutC R v.tc v.rsel a).qbar:=
        Finset.mem_image.mpr ⟨b,hb,rfl⟩
      have hh:=actualOldCopiedQbarPhysicalReadEq432 N T T' b0 (hD b0 hb0)
        (fun e he=>hQcopy e (Finset.mem_biUnion.mpr ⟨b0,hb0,he⟩))
      rw [actualOldNativeSignedStoredValue432,actualOldNativeSignedStoredValue432]
      change (if a.1.2 b.2 then actualOldCopiedPredictorTotal432 T b0 else (actualOldCopiedPredictorTotal432 T b0)⁻¹)=_
      rw [hh]
  have he:=actualOldRegisteredEAllReadEq432 (Us a.1) (Us' a.1) (Us a.1) (Us' a.1)
    (W a.1) (W' a.1) (Q a.1) (Q' a.1) S step row v R a.2
    (actualOldPacketAgreeUnionLeft432 _ _ _ _ _ _ _ _ _ _ hP)
  have hp:=actualOldRegisteredPullReadEq432 (Us a.1) (Us' a.1) (Us a.1) (Us' a.1)
    (W a.1) (W' a.1) (Q a.1) (Q' a.1) S step row v R a.2
    (actualOldPacketAgreeUnionRight432 _ _ _ _ _ _ _ _ _ _ hP)
  rcases a with ⟨h,a⟩
  rcases a with p|b
  · exact congrArg (fun t:ℝ=>Real.sqrt (1/384:ℝ)*t) (congrArg₂ (·-·) he hp)
  · exact congrArg (fun t:ℝ=>Real.sqrt (1/384:ℝ)*t) (congrArg₂ (·-·) he hp)

end
end Step17Source.Occupied.Marked
