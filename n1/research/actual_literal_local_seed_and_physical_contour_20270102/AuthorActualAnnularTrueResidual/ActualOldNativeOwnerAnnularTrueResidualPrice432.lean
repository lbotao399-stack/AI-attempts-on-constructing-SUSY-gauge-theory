import ActualOldNativeOwnerLocalEq106Reads432
import ActualOldNativeCanonicalRowSupportRadius432
import ActualOldNativeScheduledLocalRawOffsetCoherent432
import OriginalActualAnnularAffineReserve851
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
open Matrix MeasureTheory XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851 XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualOwnerEnergyExponential851 XuGap.ActualSelectedEnergyRoster851 XuGap.ActualInnerUnionReserve851
open XuGap.ActualGeneratedAffineMask851 XuGap.ActualEnergyOccurrence851 XuGap.ActualSixPhysicalRows851 XuGap.NativeSchwartz XuGap.ActualInnerOwnerRefinement851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualInnerOwnerRefinement851
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators Matrix
open MeasureTheory
noncomputable section
set_option maxHeartbeats 3000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance rootSeedGeoNUnique20270102AnnularTrueResidual : NeZero N.val:=⟨N.ne_zero⟩
local instance rootSeedGeoMUnique20270102AnnularTrueResidual : NeZero M.val:=⟨M.ne_zero⟩
local instance rootSeedGeoMetricUnique20270102AnnularTrueResidual : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance rootSeedGeoNonemptyUnique20270102AnnularTrueResidual : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:PS M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:PS M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Qbar"=>rawPredictor432 G Ubar a β hδQ
variable (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(κmin D0:ℝ)
local notation "row"=>actualOldNativeC3CompleteScheduledRow432 J step.J κmin D0
local notation "eta"=>actualOldNativeScheduledFiveRate432 J step.J κmin D0
local notation "Kf"=>actualOldNativeScheduledMfCap432 J step.J κmin D0
local notation "Kn"=>actualOldNativeScheduledMnCap432 J step.J κmin D0
local notation "Ke"=>actualOldHistUniformEllCap432 J κmin row
local notation "Kec"=>actualOldHistUniformEllCap432 step.J κmin (actualOldNativeScheduledOutEllRow432 J step.J κmin D0)
local notation "G0"=>actualOldNativeLiftGeom432 eta
local notation "H0"=>actualOldNativeLiftGeom432 (eta/2)
local notation "WCap"=>((3*(Fintype.card HistTwo:ℝ)*Kec)*H0)
local notation "BCap"=>Real.sqrt (row).cdout+WCap
local notation "EF"=>actualOldNativeFineEllCap432 eta Ke
variable (v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "S"=>actualOldDiagonalHistory432 steps
local notation "Xbar"=>registeredOrdinaryInput S step row v Ubar Ubar V Qbar cut
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
variable {Flag:Type}[Fintype Flag][DecidableEq Flag]
variable (flag:Flag→NativeSite M.val)(Bad:Finset Flag)
local notation "Seed"=>actualChosenSeeds Sf Sn Bad
variable (sites0:↥(actualChosenSeeds Sf Sn Bad)→Finset (NativeSite M.val))
variable (tag:PS M.val→FrameOrder)(r:ℝ)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "A0"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites0 r tree
local instance rootSeedGeoActUnique20270102AnnularTrueResidual : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
variable (y:ℝ)(z:ActualOldOrdinaryActiveCol432 N M step.L sites0 r
  (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)→ℝ)
local notation "Uheld"=>actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites0 r A0 V UF (Real.sqrt y)⁻¹ z


local notation "Qheld"=>rawPredictor432 G Uheld a β hδQ
local notation "X"=>registeredOrdinaryInput S step row v Uheld Ubar V Qheld cut

local notation "D"=>actualOldNativeAllChannelMovingEnergy432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v cut Uheld
local notation "fine"=>actualOldNativeOwnerFineAnchor432 (N:=N) (M:=M) step.L
local notation "noise"=>actualOldNativeOwnerNoiseAnchor432 (M:=M)
local notation "coarse"=>actualOldNativeOwnerCoarseAnchor432 (M:=M)
local notation "compl"=>actualOldNativeOwnerComplementAnchor432 (M:=M)
local notation "affine"=>fun h b=>actualOldNativeAllChannelRowAnchor432 N M step.L (h,b)
local notation "w"=>fun (_:H)=>(1/384:ℝ)
local notation "selected"=>actualOldNativeCanonicalSelectedParent432 (hNM:=hNM) T V cut sites0 r tag
local notation "current"=>actualOldNativeCanonicalHeldAffine432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
  a β hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen (Real.sqrt y)⁻¹ z
local notation "mean"=>actualOldNativeCanonicalMeanAffine432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
  a β hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen
local notation "frozen"=>(Finset.univ:Finset (Link N.val)).filter fun e=>actualFrozenLink sites0 step.L r tree e=true
local notation "fsite"=>fun (e:Link N.val)=>nativeCenteredParent (m:=M.val) step.L e.1
variable (sg:ℂ)
local notation "DeTy"=>Link N.val
local notation "anchorsDe"=>actualOldNativeDetPhysicalAnchors432 (m:=M.val) step.L
local notation "Aflat"=>actualOldNativeSameTagEmptyFlatGram432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a β hδQ steps row v cut tag r dchart cfrozen χfrozen
local notation "detLog"=>actualOldNativeInstalledDetLocalExponent432 (N:=N) (M:=M) step.L sites0 r tree A0 Aflat
variable (χ rho:ℝ→ℝ)(δ Wth cchart:ℝ)
variable {Klabel:Type}(selectedK:Finset Klabel)(Xsupport:Klabel→Finset (PS N.val))
local notation "covered"=>actualOldNativeInputCovered432 selectedK Xsupport
local notation "bad"=>actualOldNativeFineBad432 Uheld v.t
local notation "active"=>actualActiveLink sites0 step.L r tree
local notation "rlink"=>actualOldNativeCanonicalHeldProfileRadius432 step hNM tag sites0 r A0 (Real.sqrt y)⁻¹ z

/-! The actual selected held owner factor, same literal seed sites
and signed physical face corner. A nearby strong original row must
be a chosen fine seed and force the H200 point into the actual inner union,
provided this same installed owner factor is nonzero. No global
sector nonzero or signed raw predictor recomputation. -/
local notation "Xh"=>actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut Uheld


open XuGap.ActualAnnularAffineReserve851 XuGap.ActualCompulsoryOwnerFinal851

/- Actual original annular true residual sizes, all 384 physical
signed rows and literal scheduled constants. At the same nonzero
installed owner, every true fine cut-hit face within the cap would
force the annular H200 point into its inner union if strong. The
actual noise row uses its own original 2 Wth t threshold; the copied
carry remains literal and is priced by the existing uniform
scheduled raw-offset theorem. These are hFT/hBT, not affine size. -/
include a β in
theorem actualOldNativeOwnerAnnularTrueResidualPrice432 (βc:ℂ)
    (hSites:sites0=generatedSeedSites Xbar step.L flag Sf Sn Bad)
    (o:originalFullSeedComponent851 sites0 r)(hr:0≤r)
    (hδ:0<δ)(ht:0<v.t)(hδsmall:2*δ≤1)(hW:0<Wth)
    (hχ:∀s:ℝ,4≤s→χ s=0)
    (hOwner:actualOldNativeCanonicalHeldInstalledOwnerComplex432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v cut Sf Sn sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
      selectedK Xsupport βc o≠0)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hD0:0≤D0)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D0)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D0≤(step.L:ℝ)^2)
    (htc:0≤v.tc)(hRsel:0<v.rsel)(hσ:v.rsel⁻¹≤eta/2)(htc2:v.tc≤2*v.t)
    (hReach:(cut:ℝ)/(step.L:ℝ)+1≤2*r):
    let Cf:=Real.sqrt (row).cdfine+EF+(36*Kf*G0*BCap*2)/(step.L:ℝ)^2
    let Cn0:=2*Wth*Real.sqrt step.κ+36*Kn*G0*BCap*2
    let C:=max Cf Cn0
    (∀h p,outerOwner (actualInnerUnionMask sites0 r o) (nativeFullH200Mask sites0 r o)
      (fine h p)=true→∀i c,|trueFineResidual (Xh h) p i c|≤C*v.t)∧
    (∀h p,outerOwner (actualInnerUnionMask sites0 r o) (nativeFullH200Mask sites0 r o)
      (noise h p)=true→∀c,|trueNoiseResidual (Xh h) p c|≤C*v.t):=by
  intro Cf Cn0 C
  classical
  have hOuter(x:NativeSite M.val)(hx:outerOwner (actualInnerUnionMask sites0 r o)
      (nativeFullH200Mask sites0 r o) x=true):
      nativeFullH200Mask sites0 r o x=true∧actualInnerUnionMask sites0 r o x=false:=by
    cases hF:nativeFullH200Mask sites0 r o x <;> cases hI:actualInnerUnionMask sites0 r o x <;>
      simp [outerOwner,hF,hI] at hx ⊢
  have hPrice(h:H):=
    actualOldNativeScheduledLocalRawOffset432 J steps step κmin D0 hA hJ hOdd hL hK hJK hKJ
      hmin hκ hκs hD0 hDen hBlock hNM v
      (actualOldNativeAffineSignedField432 Uheld h) (actualOldNativeAffineSignedField432 Ubar h)
      (actualOldNativeAffineSignedField432 V h) (actualOldNativeAffineSignedField432 Qheld h) cut
      htc hRsel hσ v.t 2 v.t (2*Wth*v.t) ht.le (by norm_num) htc2 ht.le
  constructor
  · intro h p hp i c
    obtain ⟨hFull,hOut⟩:=hOuter _ hp
    have hw:∀f∈actualOldNativeAffineReachedFineFaces432 cut p,
        chord ((Xh h).fineGroup f)≤v.t:=by
      intro f hf
      by_contra! hStrong
      have hd0:=actualOldNativeReachedFineAnchorDist432 (step:=step) (hNM:=hNM) cut h p f i c hf
      have hd:dist (fine h p) (fine h f)≤2*r:=hd0.trans hReach
      have hinner:=actualOldNativeH200StrongFineWide432 (hNM:=hNM) T V axialDecode member decode
        δF δQ Cn a β hδQ steps row v cut Sf Sn flag Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
        selectedK Xsupport βc hSites o hr hδ ht hδsmall hχ hOwner h f (fine h p) hFull hStrong hd
      rw [hOut] at hinner
      contradiction
    have hh:=(hPrice h).1 (p,i,c) hw
    change |trueFineResidual (Xh h) p i c|≤_ at hh
    refine hh.trans ?_
    have he:v.t*(Real.sqrt (row).cdfine+EF)+(36*Kf*G0*BCap*2)*v.t/(step.L:ℝ)^2=Cf*v.t:=by
      unfold Cf
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le
  · intro h p hp c
    obtain ⟨hFull,hOut⟩:=hOuter _ hp
    have hw:chord ((Xh h).noiseGroup p)≤2*Wth*v.t:=by
      by_contra! hStrong
      have hd:dist (noise h p) (noise h p)≤2*r:=by rw [dist_self];positivity
      have hinner:=actualOldNativeH200StrongNoiseWide432 (hNM:=hNM) T V axialDecode member decode
        δF δQ Cn a β hδQ steps row v cut Sf Sn flag Bad sites0 tag r UF dchart cfrozen χfrozen y z sg χ rho δ Wth cchart
        selectedK Xsupport βc hSites o hr ht hW hχ hOwner h p (noise h p) hFull hStrong hd
      rw [hOut] at hinner
      contradiction
    have hh:=(hPrice h).2 (p,c) hw
    change |trueNoiseResidual (Xh h) p c|≤_ at hh
    refine hh.trans ?_
    have he:2*Wth*v.t*Real.sqrt step.κ+(36*Kn*G0*BCap*2)*v.t=Cn0*v.t:=by
      unfold Cn0
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerAnnularTrueResidualPrice432
