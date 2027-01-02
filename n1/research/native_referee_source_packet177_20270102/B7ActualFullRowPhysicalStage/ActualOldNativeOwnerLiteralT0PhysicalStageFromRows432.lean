import ActualOldNativeOwnerLiteralT0EnergySpecialized432
import ActualOldNativeCanonicalInstalledOwnerPhysicalStage432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualCompulsoryOwnerFinal851
open Filter Topology Matrix MeasureTheory XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851 XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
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
local instance b7FullOwnerJoinNUnique20270102AnnularMismatch : NeZero N.val:=⟨N.ne_zero⟩
local instance b7FullOwnerJoinMUnique20270102AnnularMismatch : NeZero M.val:=⟨M.ne_zero⟩
local instance b7FullOwnerJoinMetricUnique20270102AnnularMismatch : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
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
local instance b7FullOwnerJoinActUnique20270102AnnularMismatch : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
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


variable (y:ℝ)(z:ActualOldOrdinaryActiveCol432 N M step.L sites0 r
  (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)→ℝ)
local notation "Aflat"=>actualOldNativeSameTagEmptyFlatGram432 (hNM:=hNM) T axialDecode member decode
  δF δQ Cn aInput bInput hδQ steps row v cut tag r dchart cfrozen χfrozen
variable (χ rho:ℝ→ℝ)(δ Wth cchart:ℝ)
variable {Klabel:Type}(selectedK:Finset Klabel)(Xsupport:Klabel→Finset (PS N.val))

/-- Literal T0 specialization of the two exact native bridges. The
same actual live inner/annular energy premises are the inferred arguments
of the original specialized energy proof below: no independent hEnergy or
hAncillary callback. Actual geometric/local Taylor proofs and matrix floor
proofs are still supplied by their native stage sources. The compulsory
coefficient is c0/2; the actual one-time ancillary cost consumes half of
that energy reserve. -/
noncomputable abbrev actualOldNativeOwnerLiteralT0PhysicalStageFromRows432 :=
  fun (βc:ℂ)(o:originalFullSeedComponent851 sites0 r)
    (hSites:sites0=generatedSeedSites Xbar step.L id Sf Sn Bad)
    (hr:200+12*((step.J+3:ℕ):ℝ)≤r)(hcut:(cut:ℝ)≤(step.L:ℝ)*r)
    (m C:ℝ)(hm:0<m)(hC:0≤C)
    (hFloorA:(fullSelectedGram Win A0-m•(1:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)).PosSemidef)
    (hFloorF:(Aflat-m•(1:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)).PosSemidef)
    (hDiffR:∀i,∑j,|(fullSelectedGram Win A0-Aflat) i j|≤C)
    (hDiffC:∀j,∑i,|(fullSelectedGram Win A0-Aflat) i j|≤C)
    (hχ:∀u,0≤χ u∧χ u≤1)(hρ:∀u,0≤rho u∧rho u≤1)
    (s:ℝ)(rCurve tCurve:ℝ→ℝ)(Cr ct c0:ℝ)
    (hCr:0≤Cr)(hct:0<ct)(hc0:0<c0)
    (hrCurve:∀ᶠ q in atTop,0≤rCurve q∧rCurve q≤Cr*q^2)
    (htCurve:∀ᶠ q in atTop,ct*Real.exp (-q/2)*Real.exp ((Real.log q)^2)≤tCurve q)
    (hrEq:r=rCurve s)(htEq:v.t=tCurve s)(hyEq:y=Real.exp s)
    (hCut:actualOldNativeCanonicalOwnerStageCutoff432 step.L rCurve tCurve Cr ct
      (3*C/(2*m)) ((Fintype.card (ActualOldNativeT0AxialTag432 step.L step.J):ℝ)+
        Fintype.card (ActualOldNativeT0BondTag432 step.L step.J)) (c0/2)
      hCr hct (by positivity) (by positivity) (by linarith) hrCurve htCurve≤s)
    (center ell:ℝ)(hell:0<ell)(hdel:12≤ell^30)(hcenter:3*y/4≤center)
    (hDisk:‖βc-(center:ℂ)‖≤3*y/ell^30)
    (Acap Etay Vcap Dm Dg:ℝ) =>
  have hr1:1≤r:=by linarith [show 0≤((step.J+3:ℕ):ℝ) by positivity]
  have hy:0<y:=by rw [hyEq];positivity
  have hβ0:= (actualOldNativeAncillaryBetaHalf432 βc y center ell hy hell hdel hcenter hDisk).1
  let hLift:=actualOldNativeAllChannelLiteralT0Lift432 (hNM:=hNM) order
  let hOwner:=actualOldNativeCanonicalInstalledOwnerPhysicalStage432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn aInput bInput hδQ steps row v cut Sf Sn Bad sites0 tag r UF dchart cfrozen χfrozen y z χ rho δ Wth cchart
    selectedK Xsupport βc o hSites hr1 m C hm hC hFloorA hFloorF hDiffR hDiffC hχ hρ
    s rCurve tCurve Cr ct (c0/2) hCr hct (by linarith) hrCurve htCurve hrEq htEq hyEq hCut
    center ell hell hdel hcenter hDisk
  let hRows:=actualOldNativeOwnerLiteralT0EnergySpecialized432 (hNM:=hNM) order V
    δF δQ Cn aInput bInput hδQ J0 κmin D0 steps v cut Sf Sn Bad sites0 tag r UF dchart cfrozen χfrozen
    (Real.sqrt y)⁻¹ z o hLift hr hcut βc c0 Acap Etay Vcap Dm Dg hc0.le hβ0
  fun hLocal hA hE hV hcd hκ hcdc hFine hFT hFA hFE hBT hBA hBE hCoarse hCarry hMismatch hDefect hDelay =>
    hOwner (hRows hLocal hA hE hV hcd hκ hcdc hFine hFT hFA hFE hBT hBA hBE hCoarse hCarry hMismatch hDefect hDelay).1
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerLiteralT0PhysicalStageFromRows432
