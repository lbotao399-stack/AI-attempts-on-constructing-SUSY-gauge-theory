import ActualOldNativeSelectedCarryCandidateGood432
import ActualOldNativeAllChannelGoodCandidateRows432
import ActualOldNativeAllChannelCanonicalSelectedRows432
/-! Final actual selected canonical copied affine f good-side
reentry from the literal same raw field/tag/Bad seed registry,
actual signed carry candidate geometry and explicit scale clearance. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualNativeCurvatureChord851 XuGap.ActualChosenSeedSector851 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
open XuGap.ActualRepairCompatiblePair851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Us" => fun h=>actualOldNativeAffineSignedField432 Ubar h
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ

variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(cut:ℕ)





local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (U:Config N.val)(Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
  (Bad:Finset (NativeSite M.val))(r:ℝ)(tag:Site M.val→FrameOrder)
local notation "Qraw"=>rawPredictor432 G U a b hδQ
local notation "S"=>actualOldDiagonalHistory432 steps
local notation "Xraw"=>registeredOrdinaryInput S step row v U Ubar V Qraw cut
local notation "sites"=>generatedSeedSites Xraw step.L id Sf Sn Bad
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
local notation "D"=>actualOldNativeAffineChosenBond432 (hNM:=hNM) T V idH
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "cd"=>row.cdfine
local notation "κ"=>step.κ


variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "sf"=>actualOldNativeAffineSelectFine432 (step:=step) sites r tree cut
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree
local notation "af"=>actualOldNativeCanonicalFrozenVec432 step.L sites r tree V UF dchart cfrozen v.t χfrozen


local notation "A"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen
local notation "X" h=>actualOldNativeAllChannelCopiedInput432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v V cut h
local notation "P0"=>actualOldNativeAllChannelGoodCandidateRoster432 step cut
local notation "AG"=>actualOldNativeAllChannelGoodRows432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v V cut sf sb af P0

theorem actualOldNativeCanonicalSelectedGoodRowsf432(hOdd:step.L%2=1)
    (hBad:Bad=actualOldNativeOutputBadSites432 S step row v U Ubar V Qraw cut)
    (P:ℕ)(hLift:∀h i j,|(T h).lift i j|≤(P:ℤ))
    (Rg:ℝ)(hRg:0≤Rg)(ht:0<v.tc)(hr:0<v.rsel)(hdelay:v.rsel*Real.log (2/v.tc)≤Rg)
    (hFine:((cut/step.L+1:ℕ):ℝ)+Rg+2≤10*r-((cut+4:ℕ):ℝ)/(step.L:ℝ)-2)
    (hNoise:((cut/step.L:ℕ):ℝ)+Rg+2≤10*r-((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)-2)
    (q:ActualOldNativeAllChannelInputRow432 N M):
    (AG).f q=(A).f q:=by
  unfold actualOldNativeAllChannelCanonicalSelectedRows432
  apply actualOldNativeAllChannelGoodCandidateRowsf432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v V cut sf sb af q
  · intro _
    exact ht
  · intro hsel c hc
    rcases q with ⟨h,f|e⟩
    · change sf h f.1=true at hsel
      exact actualOldNativeSelectedFineCarryCandidateGood432 S step row v U Ubar V Qraw cut
        Sf Sn Bad r tree hNM hOdd hBad h f c hsel hc Rg hRg ht hr hdelay hFine
        (Us h) (Us h) (actualOldNativeAffineSignedField432 Qbar h)
    · change sb h e.1=true at hsel
      exact actualOldNativeSelectedNoiseCarryCandidateGood432 S step row v U Ubar V Qraw cut
        Sf Sn Bad r tree hNM T hBad P hLift h e c hsel hc Rg hRg ht hr hdelay hNoise
        (Us h) (Us h) (actualOldNativeAffineSignedField432 Qbar h)

theorem actualOldNativeCanonicalSelectedGoodRowsL432(q:ActualOldNativeAllChannelInputRow432 N M)
    (p:ActualOldDirectCol432 N):(AG).L q p=(A).L q p:=rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalSelectedGoodRowsf432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalSelectedGoodRowsL432
