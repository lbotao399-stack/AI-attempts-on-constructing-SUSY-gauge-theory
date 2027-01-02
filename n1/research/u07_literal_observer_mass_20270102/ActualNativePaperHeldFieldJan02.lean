import ActualNativePaperSelectedRowsJan02
import ActualOldReverseHeldWeightedAffineOwnerValues432
import ActualOldOccupiedPhysicalGuardedPrior432
import ActualOldNativeAllChannelHeldEnergyBank432
import ActualOldNativeHeldProfileRegistration432
import ActualOldReverseHeldRawPredictorSource432

/-! Same actual full selected bank and held completion, before
the current local owner admission test. SOURCE ONLY until
original duplicate coimports resolved and native replay. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPhysicalRowPriceBinding851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read Key I J:Type}
  [Fintype I][Nonempty I][DecidableEq I]
  [Fintype J][Nonempty J][DecidableEq J]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualFirstSignedChannel432
local notation "idH"=>actualFirstIdentityChannel432
variable (P:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key J)
local notation "C"=>P.common
local notation "Tree"=>actualOldOrdinaryForestTreeMask432 C.forest
variable (V:Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V)
variable (Tn:H→ActualFirstSharedProtectedSiteTable432 N M C.gaugeStep.L C.gaugeStep.J (I:=I))
variable (hTable:∀h:H,T.sites h=actualOldNativeAffineChosenTable432 (hNM:=C.hNM) Tn V h)
variable (hCopy:actualOldOrdinaryCopiedField432 N C.gaugeStep.L V=centeredReplica (n:=N.val) C.gaugeStep.L V)
variable (tag:Site M.val→FrameOrder)(hTree:Tree=actualOldNativeRawLocalTreeMask432 C.gaugeStep.L C.gaugeStep.hL C.hNM tag)

variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin C.gaugeStep.L):=⟨fun _=>⟨0,C.gaugeStep.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin C.gaugeStep.J→Fin 4→Fin C.gaugeStep.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "Ubar"=>centeredReplica (n:=N.val) C.gaugeStep.L V
local notation "G0"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=C.hNM) (Tn idH) axialDecode member decode δF δQ Cn
local notation "Qbar"=>rawPredictor432 G0 Ubar a b hδQ
variable (v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "NativeInput"=>actualOldNativeAllChannelCopiedInput432 (hNM:=C.hNM) Tn V axialDecode member decode δF δQ Cn a b hδQ C.gaugeHs C.row v V cut
local notation "NativeL"=>actualOldNativeAllChannelRawL432 (hNM:=C.hNM) Tn V axialDecode member decode δF δQ Cn a b hδQ C.gaugeHs C.row v V cut
local notation "NativeOffset"=>actualOldNativeAllChannelRawOffset432 (hNM:=C.hNM) Tn V axialDecode member decode δF δQ Cn a b hδQ C.gaugeHs C.row v V cut

variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "sf"=>actualOldOrdinarySelectFine432 (step:=C.gaugeStep)(cutF:=C.cutF) sites r Tree cut
local notation "sb"=>actualOldOrdinarySelectNoise432 T sites r Tree
local notation "sfn"=>actualOldNativeAffineSelectFine432 (step:=C.gaugeStep) sites r Tree cut
local notation "sbn"=>actualOldNativeAffineSelectNoise432 (hNM:=C.hNM) Tn V sites r Tree
local notation "AF"=>actualOldOrdinaryFrozenVec432 N M C.gaugeStep.L sites r Tree
    (actualOldRawFrozenLogVec432 (actualOldOrdinaryCopiedField432 N C.gaugeStep.L V) UF dchart cfrozen v.t χfrozen)
local notation "AFn"=>actualOldNativeCanonicalFrozenVec432 C.gaugeStep.L sites r Tree V UF dchart cfrozen v.t χfrozen
local notation "PaperRows"=>fun Qcopy=>actualExplicitSelectedRowsQJan02 P V T v cut sites r UF dchart cfrozen χfrozen Qcopy
local notation "NativeRows"=>actualOldNativeAllChannelSelectedAffineRows432 (hNM:=C.hNM) Tn V axialDecode member decode δF δQ Cn a b hδQ C.gaugeHs C.row v V cut sfn sbn AFn
local notation "NativeCanonical"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=C.hNM) Tn V axialDecode member decode δF δQ Cn a b hδQ C.gaugeHs C.row v cut sites r tag UF dchart cfrozen χfrozen


local notation "Act" => ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r Tree
local notation "TreeNative" => actualOldNativeRawLocalTreeMask432 C.gaugeStep.L C.gaugeStep.hL C.hNM tag
local notation "ActNative"=>ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r TreeNative
local instance : DecidableEq Act:=Classical.decEq _
local instance : DecidableEq ActNative:=Classical.decEq _

variable (Sraw:Finset (Link N.val))(Zreads:Finset Act)(unused:Act→ℝ)(y:ℝ)(hy:0<y)
variable (Qcopy:Config M.val)
local notation "A" => actualExplicitGaugeChartWithCopyQJan02 P V T v cut sites r UF dchart cfrozen χfrozen
  Sraw Zreads unused y hy Qcopy
variable (hQ:∀h:H,∀e:RegisteredBond M.val,sb h e=true→
    Qcopy (actualOldNativeAffineSignedStored432 h e)=Qbar (actualOldNativeAffineSignedStored432 h e))

/-- Preserve the actual complete global active-coordinate vector.
Native z at the same physical slot reads current local Used value
if present, otherwise the actual held unused value. This is not
zeroing the complement or integrating it a second time. -/
def actualNativeLocalCompletionJan02(z:A.used→ℝ):ActNative→ℝ :=
  fun i=>actualHeldCompletion A.used z A.unused
    (cast (congrArg (ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r) hTree.symm) i)

theorem actualNativePaperCanonicalRowsJan02: A.rows=NativeCanonical:=by
  change PaperRows Qcopy=NativeCanonical
  cases hP:PaperRows Qcopy with
  | mk LP fP =>
    cases hN:NativeCanonical with
    | mk LN fN =>
      have hL:LP=LN:=by
        funext p q
        have h:=actualNativePaperCanonicalLJan02 P V T Tn hTable hCopy tag hTree
          axialDecode member decode δF δQ Cn a b hδQ v cut sites r UF dchart cfrozen χfrozen Qcopy p q
        rw [hP,hN] at h
        exact h
      have hF:fP=fN:=by
        funext p
        have h:=actualNativePaperCanonicalOffsetJan02 P V T Tn hTable hCopy tag hTree
          axialDecode member decode δF δQ Cn a b hδQ v cut sites r UF dchart cfrozen χfrozen Qcopy hQ p
        rw [hP,hN] at h
        exact h
      rw [hL,hF]

/-- The following explicit equality is best checked on a general
tree parameter, then specialized to the exact original forest
tree equality. Both sides use the same actual native window
definition; a duplicate module must not be redefined in parallel. -/
theorem actualHeldNativeFieldTreeTransportJan02
    (tree tree':Link N.val→Bool)(ht:tree=tree')
    (Ubar UF:Config N.val)(g:ℝ)
    (R:XuGap.Sprint19.Rows (Link N.val×Fin 3) (ActualOldAllChannelInputRow432 N M))
    (z:ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r tree→ℝ):
    actualHeldNativeField (actualOldOrdinaryNativeWindows432 N M C.gaugeStep.L sites r tree)
      R g Ubar UF (actualFrozenLink sites C.gaugeStep.L r tree) z =
    actualHeldNativeField (actualOldOrdinaryNativeWindows432 N M C.gaugeStep.L sites r tree')
      R g Ubar UF (actualFrozenLink sites C.gaugeStep.L r tree')
      (fun i=>z (cast (congrArg (ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r) ht.symm) i)):=by
  subst tree'
  rfl

theorem actualNativePaperHeldFieldJan02(z:A.used→ℝ):
    A.rawNative z =
      actualOldNativeCanonicalHeldRaw432 N M C.gaugeStep C.hNM tag sites r
        NativeCanonical V UF (Real.sqrt y)⁻¹
        (actualNativeLocalCompletionJan02 P V T tag hTree v cut sites r UF dchart cfrozen χfrozen
          Sraw Zreads unused y hy Qcopy z):=by
  unfold ActualOrdinaryHeldPhysicalCoordinates.rawNative actualOldNativeCanonicalHeldRaw432
    actualNativeLocalCompletionJan02
  have hRows:=actualNativePaperCanonicalRowsJan02 P V T Tn hTable hCopy tag hTree
    axialDecode member decode δF δQ Cn a b hδQ v cut sites r UF dchart cfrozen χfrozen
    Sraw Zreads unused y hy Qcopy hQ
  rw [hRows]
  change actualHeldNativeField (actualOldOrdinaryNativeWindows432 N M C.gaugeStep.L sites r Tree)
    NativeCanonical (Real.sqrt y)⁻¹ (actualOldOrdinaryCopiedField432 N C.gaugeStep.L V)
    UF (actualFrozenLink sites C.gaugeStep.L r Tree) (actualHeldCompletion A.used z A.unused) = _
  rw [hCopy]
  exact actualHeldNativeFieldTreeTransportJan02 P sites r Tree TreeNative hTree Ubar UF
    (Real.sqrt y)⁻¹ NativeCanonical (actualHeldCompletion A.used z A.unused)


theorem actualHeldCoordinateTreeTransportJan02
    (tree tree':Link N.val→Bool)(ht:tree=tree')
    (g:ℝ)
    (R:XuGap.Sprint19.Rows (Link N.val×Fin 3) (ActualOldAllChannelInputRow432 N M))
    (z:ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r tree→ℝ)
    (q:Link N.val×Fin 3):
    actualHeldCoordinate (actualOldOrdinaryNativeWindows432 N M C.gaugeStep.L sites r tree) R g z q=
    actualHeldCoordinate (actualOldOrdinaryNativeWindows432 N M C.gaugeStep.L sites r tree') R g
      (fun i=>z (cast (congrArg (ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r) ht.symm) i)) q:=by
  subst tree'
  rfl

theorem actualNativePaperHeldCoordinateJan02(g:ℝ)(zz:Act→ℝ)(q:Link N.val×Fin 3):
    actualHeldCoordinate A.w A.rows g zz q=
    actualHeldCoordinate (actualOldOrdinaryNativeWindows432 N M C.gaugeStep.L sites r TreeNative)
      NativeCanonical g
      (fun i=>zz (cast (congrArg (ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r) hTree.symm) i)) q:=by
  rw [actualNativePaperCanonicalRowsJan02 P V T Tn hTable hCopy tag hTree
    axialDecode member decode δF δQ Cn a b hδQ v cut sites r UF dchart cfrozen χfrozen
    Sraw Zreads unused y hy Qcopy hQ]
  exact actualHeldCoordinateTreeTransportJan02 P sites r Tree TreeNative hTree g NativeCanonical zz q

theorem actualNativePaperHeldRadiusJan02(z:A.used→ℝ)(e:Link N.val):
    actualOldOccupiedHeldPhysicalRadius432 A z e=
    actualOldNativeCanonicalHeldProfileRadius432 C.gaugeStep C.hNM tag sites r
      NativeCanonical (Real.sqrt y)⁻¹
      (actualNativeLocalCompletionJan02 P V T tag hTree v cut sites r UF dchart cfrozen χfrozen
        Sraw Zreads unused y hy Qcopy z) e:=by
  unfold actualOldOccupiedHeldPhysicalRadius432 actualOldNativeCanonicalHeldProfileRadius432
    actualNativeLocalCompletionJan02
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [actualNativePaperHeldCoordinateJan02 P V T Tn hTable hCopy tag hTree
    axialDecode member decode δF δQ Cn a b hδQ v cut sites r UF dchart cfrozen χfrozen
    Sraw Zreads unused y hy Qcopy hQ]

theorem actualNativePaperHeldCurrentJan02(z:A.used→ℝ)(h:H)(p:InputRow (RegisteredFace N.val) (RegisteredBond M.val)):
    actualOldReverseHeldWeightedAffineCurrent432 A z h p=
    actualOldNativeCanonicalHeldAffine432 (hNM:=C.hNM) Tn V axialDecode member decode
      δF δQ Cn a b hδQ C.gaugeHs C.row v cut sites r tag UF dchart cfrozen χfrozen
      (Real.sqrt y)⁻¹
      (actualNativeLocalCompletionJan02 P V T tag hTree v cut sites r UF dchart cfrozen χfrozen
        Sraw Zreads unused y hy Qcopy z) h p:=by
  unfold actualOldReverseHeldWeightedAffineCurrent432 actualOldNativeCanonicalHeldAffine432
    actualNativeLocalCompletionJan02
  simp_rw [actualNativePaperHeldCoordinateJan02 P V T Tn hTable hCopy tag hTree
    axialDecode member decode δF δQ Cn a b hδQ v cut sites r UF dchart cfrozen χfrozen
    Sraw Zreads unused y hy Qcopy hQ]
  rw [actualNativePaperCanonicalRowsJan02 P V T Tn hTable hCopy tag hTree
    axialDecode member decode δF δQ Cn a b hδQ v cut sites r UF dchart cfrozen χfrozen
    Sraw Zreads unused y hy Qcopy hQ,add_comm]

theorem actualNativePaperHeldMeanJan02(h:H)(p:InputRow (RegisteredFace N.val) (RegisteredBond M.val)):
    actualOldReverseHeldWeightedAffineMean432 A h p=
    actualOldNativeCanonicalMeanAffine432 (hNM:=C.hNM) Tn V axialDecode member decode
      δF δQ Cn a b hδQ C.gaugeHs C.row v cut sites r tag UF dchart cfrozen χfrozen h p:=by
  unfold actualOldReverseHeldWeightedAffineMean432 actualOldNativeCanonicalMeanAffine432
    actualOldNativeCanonicalHeldAffine432
  simp_rw [actualNativePaperHeldCoordinateJan02 P V T Tn hTable hCopy tag hTree
    axialDecode member decode δF δQ Cn a b hδQ v cut sites r UF dchart cfrozen χfrozen
    Sraw Zreads unused y hy Qcopy hQ]
  rw [actualNativePaperCanonicalRowsJan02 P V T Tn hTable hCopy tag hTree
    axialDecode member decode δF δQ Cn a b hδQ v cut sites r UF dchart cfrozen χfrozen
    Sraw Zreads unused y hy Qcopy hQ,add_comm]


/-- Same registered original moving raw six-row source, including
the exact same moving Q on original held field and physical tag
tuple. The Ubar/physical signed cut reindexing is literal. -/
theorem actualNativePaperMovingInputJan02(z:A.used→ℝ)(h:H):
    actualOldReverseHeldTaggedMovingInput432 G0 A a b hδQ C.gaugeHs C.gaugeStep C.row v
      V C.cutC cut z h=
    actualOldNativeAllChannelMovingInput432 (hNM:=C.hNM) Tn V axialDecode member decode
      δF δQ Cn a b hδQ C.gaugeHs C.row v cut (A.rawNative z) h:=by
  unfold actualOldReverseHeldTaggedMovingInput432 actualOldReverseHeldMovingInput432
    actualOldReverseHeldRawQ432 actualOldNativeAllChannelMovingInput432
  change registeredOrdinaryInput (actualOldDiagonalHistory432 C.gaugeHs) C.gaugeStep C.row v
    (actualOldOrdinarySignedNativeField432 N C.cutF (A.rawNative z) h)
    (actualOldOrdinarySignedNativeField432 N C.cutF (actualOldOrdinaryCopiedField432 N C.gaugeStep.L V) h)
    (actualOldOrdinarySignedNativeField432 M C.cutC V h)
    (actualOldOrdinarySignedNativeField432 M C.cutC (rawPredictor432 G0 (A.rawNative z) a b hδQ) h) cut=_
  rw [actualNativePaperSignedFieldJan02,actualNativePaperSignedFieldJan02,hCopy,
    actualNativePaperSignedFieldJan02,actualNativePaperSignedFieldJan02]

end
end Step17Source.Occupied.Marked
