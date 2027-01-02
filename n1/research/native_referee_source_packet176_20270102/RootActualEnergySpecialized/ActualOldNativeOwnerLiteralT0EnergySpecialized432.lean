import ActualOldNativeCanonicalHeldAffineDefinition432
import ActualOldNativeOwnerLiteralT0AnnularMismatchDefect432
import ActualOldNativeOwnerAnnularTrueResidualPrice432
import ActualOldNativeAnnularFineGood432
import ActualOldNativeAnnularCoarseGoodSameSites432
import ActualOldNativeScheduledAffectedRowCaps432
import ActualOldNativeOwnerSignedOuterCardPrice432
import ActualOldNativeAnnularPhysicalLossFromBudget432
import ActualOldNativeOwnerFullEnergyFromRows432
import ActualOldNativeOwnerAnnularUnaffectedAnchor432
import ActualOldNativeOwnerLiteralT0HeldWeakMismatchDefectBudget432
import ActualOldNativeLiteralT0OwnerWeakRouteBounds432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualCompulsoryOwnerFinal851
open Matrix MeasureTheory XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851 XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualOwnerEnergyExponential851 XuGap.ActualSelectedEnergyRoster851 XuGap.ActualInnerUnionReserve851
open XuGap.ActualGeneratedAffineMask851 XuGap.ActualEnergyOccurrence851 XuGap.ActualSixPhysicalRows851 XuGap.NativeSchwartz XuGap.ActualInnerOwnerRefinement851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualInnerOwnerRefinement851
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualSeedOwnerCardinality851 XuGap.ActualOwnerEnergyBinding851 XuGap.ActualAnnularAffineReserve851 XuGap.ActualNativeOwnerRawReserve851 XuGap.ActualWeightedAnnularNative851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance ownerEnergySpecializedrootSeedGeoNUnique20270102AnnularMismatch : NeZero N.val:=⟨N.ne_zero⟩
local instance ownerEnergySpecializedrootSeedGeoMUnique20270102AnnularMismatch : NeZero M.val:=⟨M.ne_zero⟩
local instance ownerEnergySpecializedrootSeedGeoMetricUnique20270102AnnularMismatch : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}



local instance : Nonempty (ActualOldNativeT0BondTag432 step.L step.J):=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (order:PS M.val→FrameOrder)(V:Config M.val)
local notation "T"=>actualOldNativeAllChannelLiteralT0432 (N:=N) (M:=M) (step:=step) (hNM:=hNM) order
local notation "axialDecode"=>fun (_:PS M.val) (x:(ActualOldNativeT0AxialTag432 step.L step.J))=>x
local notation "member"=>fun (_:Link M.val) (x:(ActualOldNativeT0BondTag432 step.L step.J))=>x.val
local notation "decode"=>fun (_:Link M.val)=>actualOldNativeT0BondDecode432 step.L step.J
variable (δF δQ Cn:ℝ)(aInput:PS M.val→ActualOldNativeT0AxialTag432 step.L step.J)(bInput:Link M.val→ActualOldNativeT0BondTag432 step.L step.J)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Qbar"=>rawPredictor432 G Ubar aInput bInput hδQ
variable (J0:ℕ)(κmin D0:ℝ)(steps:List ActualOrdinaryHistoryStep)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "row"=>actualOldNativeC3CompleteScheduledRow432 J0 step.J κmin D0
local notation "η"=>actualOldNativeScheduledFiveRate432 J0 step.J κmin D0
local notation "Kf"=>actualOldNativeScheduledMfCap432 J0 step.J κmin D0
local notation "Kn"=>actualOldNativeScheduledMnCap432 J0 step.J κmin D0
local notation "Kc"=>actualOldNativeScheduledNCap432 J0 step.J κmin D0
local notation "Ke"=>actualOldHistUniformEllCap432 J0 κmin row
local notation "Kec"=>actualOldHistUniformEllCap432 step.J κmin (actualOldNativeScheduledOutEllRow432 J0 step.J κmin D0)
local notation "Kroute"=>step.L+8*actualOldNativeT0Radius432 step.L step.J
local notation "Ggeo"=>actualOldNativeLiftGeom432 η
local notation "Hgeo"=>actualOldNativeLiftGeom432 (η/2)
local notation "S"=>actualOldDiagonalHistory432 steps
local notation "Xbar"=>registeredOrdinaryInput S step row v Ubar Ubar V Qbar cut
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
local notation "flag"=> (id:NativeSite M.val→NativeSite M.val)
variable (Bad:Finset (NativeSite M.val))
local notation "Seed"=>actualChosenSeeds Sf Sn Bad
variable (sites0:↥(actualChosenSeeds Sf Sn Bad)→Finset (NativeSite M.val))
variable (tag:PS M.val→FrameOrder)(r:ℝ)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "A0"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn aInput bInput hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites0 r tree
local instance ownerEnergySpecializedrootSeedGeoActUnique20270102AnnularMismatch : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
local notation "fine"=>actualOldNativeOwnerFineAnchor432 (N:=N) (M:=M) step.L
local notation "noise"=>actualOldNativeOwnerNoiseAnchor432 (M:=M)
local notation "coarse"=>actualOldNativeOwnerCoarseAnchor432 (M:=M)
local notation "compl"=>actualOldNativeOwnerComplementAnchor432 (M:=M)
local notation "affine"=>fun h b=>actualOldNativeAllChannelRowAnchor432 N M step.L (h,b)
local notation "w"=>fun (_:H)=>(1/384:ℝ)
local notation "selected"=>actualOldNativeCanonicalSelectedParent432 (hNM:=hNM) T V cut sites0 r tag
local notation "frozen"=>(Finset.univ:Finset (Link N.val)).filter fun e=>actualFrozenLink sites0 step.L r tree e=true
local notation "fsite"=>fun (e:Link N.val)=>nativeCenteredParent (m:=M.val) step.L e.1
local notation "IR"=>XuGap.ActualSixPhysicalRows851.InputRow (RegisteredFace N.val) (Link M.val)
local notation "sf"=>actualOldNativeAffineSelectFine432 (step:=step) sites0 r tree cut
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites0 r tree
local notation "VC"=> (Real.sqrt (row).cdout+3*(Fintype.card HistTwo:ℝ)*Kec*Hgeo)*v.tc
local notation "Ctrue"=>max (Real.sqrt (row).cdfine+actualOldNativeFineEllCap432 η Ke+
        (36*Kf*Ggeo*(Real.sqrt (row).cdout+3*(Fintype.card HistTwo:ℝ)*Kec*Hgeo)*2)/(step.L:ℝ)^2)
      (2*Wth*Real.sqrt step.κ+36*Kn*Ggeo*(Real.sqrt (row).cdout+3*(Fintype.card HistTwo:ℝ)*Kec*Hgeo)*2)
local notation "Ccard"=>max (6*(step.L:ℝ)^4*405^4) (256*203^4)

def actualOldNativeOwnerEnergyEqLeft432 {A:Type} {x y:A} (_:x=y):A:=x
/-- The exact original all-channel physical held and mean row source is
specialized to the already proved weighted physical energy receiver.
The remaining local/outer source evidence and actual stage bounds are
explicit arguments of the inferred theorem. -/
noncomputable abbrev actualOldNativeOwnerLiteralT0EnergySpecialized432 :=
  fun (g:ℝ) z =>
  let A:=A0
  let hEq:=@actualOldNativeCanonicalHeldAffineDefinition432 N M
    (ActualOldNativeT0Label432 step.L step.J) inferInstance inferInstance inferInstance
    step hNM T V
    (ActualOldNativeT0AxialTag432 step.L step.J) (ActualOldNativeT0BondTag432 step.L step.J)
    inferInstance inferInstance inferInstance inferInstance
    axialDecode member decode δF δQ Cn aInput bInput hδQ steps row v cut Seed sites0 r tag UF dchart cfrozen χfrozen g z
  let cur:H→IR→ℝ:=fun h b=>actualOldNativeOwnerEnergyEqLeft432 (hEq h b)
  let U:=actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites0 r A V UF g z
  let X:=actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn aInput bInput hδQ steps row v cut U
  let mean:=actualOldNativeCanonicalMeanAffine432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
    aInput bInput hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen
  let affF:=fun (h:H) (p:RegisteredFace N.val) (i:Fin 2) (c:Fin 3)=>
    if sf h p then cur h (.inl (p,i,c))/Real.sqrt (1/384:ℝ) else trueFineResidual (X h) p i c
  let affB:=fun (h:H) (p:RegisteredBond M.val) (c:Fin 3)=>
    if sb h p then cur h (.inr (p,c))/Real.sqrt (1/384:ℝ) else trueNoiseResidual (X h) p c
  fun o hLift hr hcut βc c0 Acap Etay Vcap Dm Dg hc hβ=>
    actualOldNativeOwnerFullEnergyFromRows432 (hNM:=hNM) T V sites0 r tag cut o hLift hr hcut
      X cur mean βc c0 v.t Acap Etay Vcap Dm Dg hc hβ affF affB
      (fun h p i c hs=>by simp [affF,hs])
      (fun h p c hs=>by simp [affB,hs])
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerLiteralT0EnergySpecialized432
