import ActualOldNativeCanonicalCovarianceLargeWindow432
import ActualOldNativeAllChannelCanonicalInverseFromBothPaths432
import ActualOldNativeAllChannelCanonicalWeakInverseFromIdentityPaths432
import ActualOldNativeAllChannelSelectedWeakPaths432
import ActualOldNativeAllChannelCanonicalWeakInverse432
import ActualOldNativeAllChannelCanonicalFloorFromWeakPathsActiveCenters432
import ActualOldNativeAllChannelCanonicalWeakGram432
import ActualOldNativeInverseAndOwnWindowCapsUnified432
import ActualOldNativeSelectedFloorUniformConstants432
import ActualOldNativeAllChannelGatedDQWeakPrice432
import ActualOldNativeAllChannelCanonicalWeightedGram432
import ActualOldNativeAllChannelCanonicalWeightedCaps432
import ActualOldNativeSelectedGramFromMixedPhysicalRowsUnified432
import ActualOldNativeSignedAnchorEllPrice432
import ActualOldNativeAnchorEnvelopeToWeightedCaps432
import ActualOldNativeAllChannelDQCanonicalRadius432
import ActualOldNativeAllChannelGatedEnvelope432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeInverseShell851
  XuGap.Sprint19 XuGap.ActualPrincipalPathPower851 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeAdjointPathLipschitz851 XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualPhysicalWindowResidual851 XuGap.ActualResolventExponential851 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 2200000

variable {N M:ℕ+}
local instance b1Aff432N12 : NeZero N.val:=⟨N.ne_zero⟩
local instance b1Aff432M12 : NeZero M.val:=⟨M.ne_zero⟩
local instance b1Aff432Metric12 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "Row"=>ActualOldNativeAllChannelInputRow432 N M
local notation "Col"=>ActualOldDirectCol432 N
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Us" => fun h=>actualOldNativeAffineSignedField432 Ubar h
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1Aff432Nonempty12 : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(cut:ℕ)
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tag:XuGap.ActualFiniteSU2OverlapU01.Site M.val→FrameOrder)
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)
local notation "A"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen
local notation "X" h:arg =>actualOldNativeAllChannelCopiedInput432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
    a b hδQ steps row v V cut h
local notation "Af" h:arg f:arg =>nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h f.1)
local notation "An" h:arg e:arg =>toNativeSite (actualOldNativeAffineSignedSite432 h e.1)
local notation "Ac" q:arg =>actualOldNativePhysicalColumnAnchor432 N M step.L q
local notation "Ra"=>actualOldNativeAllChannelRowAnchor432 N M step.L
local notation "DF" h:arg f:arg c:arg q:arg =>actualOldNativeAllChannelPhysicalDF432 (step:=step) V h f c q
local notation "DQ" h:arg e:arg c:arg q:arg =>actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) T V h e c q

local notation "Gh" h:arg =>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn
local notation "Dh" h:arg e:arg =>actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e

local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
local notation "GG"=>fullSelectedGram Win A
local notation "O"=>actualOldNativeCanonicalWindowRoster432 N step.L r
local notation "Ddist"=>actualOldNativeColumnDist432 N M step.L
local instance b1AffActive12 : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites r tree):=Classical.decEq _
theorem actualOldNativeAllChannelCanonicalCovarianceFromBothPaths432
    (J:ℕ)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (P:ℕ)(hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))
    (lam ρ ε:ℝ)(hρ:0<ρ)(hlamρ:ρ<lam)(hε:0<ε)
    (hlamm:lam/(step.L:ℝ)≤actualOldHistUniformContourWidth432 J κmin row/4)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hMem:∀h e,sb h e=true→∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=(T h).member d)
    (hcd:0<row.cdfine)(hκpos:0<step.κ)(y:ℝ)(hy:0<y)
    (r0:I)(mem:ActualFirstVariableOffsetChoice step.L step.J→I)
    (hr0:(T idH).r0=r0)(hm0:(T idH).member=mem)
    (hPeriod:2*(5*step.L+12*P)+1<N.val)
    (hFpos:0<δF)(hQpos:0<δQ)
    (gu:H→Link M.val→XuGap.ActualFiniteSU2OverlapU01.Site N.val→SU2)
    (αu:ℝ)(hαu:0≤αu)
    (hαufit:αu≤Classical.choose (actualOldNativeAllChannelCopiedWeakGaugeUniform432
      (step:=step) (I:=I) P ε δF δQ hε hFpos hsmall hQpos hδQ))
    (hPairU:∀h e,sb h e=true→∀y,(y=e.1∨y=advance e.1 e.2)→∀i j o,∀f∈actualRouteReads
      (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute ((T h).lift i)))
      (actualOrderedLiftRoute o ((T h).lift j-(T h).lift i)),
      chord (actualOldLocalGaugeField432 (gu h e) ((Us) h) f)≤αu)
    (hRootU:∀h e,sb h e=true→∀y,(y=e.1∨y=advance e.1 e.2)→∀i o,∀f∈actualRouteReads
      (fineCenter step.L step.hL hNM y) (actualOrderedLiftRoute o ((T h).lift i)),
      chord (actualOldLocalGaugeField432 (gu h e) ((Us) h) f)≤αu)
    (hLineU:∀h e,sb h e=true→∀j:TagB,∀f∈actualRouteReads
      (endSigned (fineCenter step.L step.hL hNM e.1) (canonicalRoute ((T h).lift (member e j))))
      (List.replicate step.L (.inl e.2)),
      chord (actualOldLocalGaugeField432 (gu h e) ((Us) h) f)≤αu)
    (g:Col→XuGap.ActualFiniteSU2OverlapU01.Site N.val→SU2)(α:ℝ)(hα:0≤α)
    (hαfit:α≤Classical.choose (actualOldNativeAllChannelCanonicalFloorFromWeakPathsActiveCenters432
       (step:=step) row P r0 mem δF δQ hcd hκpos hFpos hsmall hQpos hδQ))
    (hMem0:∀e d,member e (decode e d)=(T idH).member d)
    (hFine:∀i∈(Win).active,∀f c,(idH,.inl (f,0,c))∈actualOldNativeAllColorRowPatch432 step.hL hNM
        (actualOldNativeAffineChosenBond432 (hNM:=hNM) T V idH) idH i.1→
      ∀l∈routeStoredLinks f.1 (nativeSelectedFaceRoute (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)),
        chord (actualOldLocalGaugeField432 (g i) Ubar l)≤α)
    (hPair:∀i∈(Win).active,∀e c,(idH,.inr (e,c))∈actualOldNativeAllColorRowPatch432 step.hL hNM
        (actualOldNativeAffineChosenBond432 (hNM:=hNM) T V idH) idH i.1→
      ∀y,(y=e.1∨y=advance e.1 e.2)→∀j k o,∀f∈actualRouteReads
        (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute ((T idH).lift j)))
        (actualOrderedLiftRoute o ((T idH).lift k-(T idH).lift j)),
        chord (actualOldLocalGaugeField432 (g i) Ubar f)≤α)
    (hRoot:∀i∈(Win).active,∀e c,(idH,.inr (e,c))∈actualOldNativeAllColorRowPatch432 step.hL hNM
        (actualOldNativeAffineChosenBond432 (hNM:=hNM) T V idH) idH i.1→
      ∀y,(y=e.1∨y=advance e.1 e.2)→∀j o,∀f∈actualRouteReads
        (fineCenter step.L step.hL hNM y) (actualOrderedLiftRoute o ((T idH).lift j)),
        chord (actualOldLocalGaugeField432 (g i) Ubar f)≤α)
    (hLine:∀i∈(Win).active,∀e c,(idH,.inr (e,c))∈actualOldNativeAllColorRowPatch432 step.hL hNM
        (actualOldNativeAffineChosenBond432 (hNM:=hNM) T V idH) idH i.1→
      ∀j:TagB,∀f∈actualRouteReads
        (endSigned (fineCenter step.L step.hL hNM e.1) (canonicalRoute ((T idH).lift (member e j))))
        (List.replicate step.L (.inl e.2)),
        chord (actualOldLocalGaugeField432 (g i) Ubar f)≤α)
    (hLarge:
      let BQ:=3*(5*((step.L+8*P:ℕ):ℝ)+ε)
      let E:=(3*(Fintype.card HistTwo:ℝ)*actualOldHistUniformEllCap432 J κmin row)*
        actualOldNativeLiftGeom432 (actualOldHistUniformContourWidth432 J κmin row/4)*Real.exp lam
      let RF:=(4:ℝ)/(step.L:ℝ)+2
      let RQ:=((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)+2
      let F0:=12*Real.exp (lam*RF)
      let N0:=3*BQ*Real.exp (lam*RQ)
      let K:=Real.sqrt (1/384:ℝ)*(Real.sqrt row.cdfine*F0+E*F0+Real.sqrt step.κ*N0)
      let B:=K*(384*(36*(step.L:ℝ)^4+12))*nativeShellConstant (lam-ρ)
      let m:=actualOldNativeUniformFloorLambda432 step.L (5*step.L+12*P) row.cdfine step.κ
      let Bw:ℝ:=B^2+1
      let hm:0<m:=(actualOldNativeSelectedFloorUniformConstants432 step.L (5*step.L+12*P) row.cdfine step.κ hcd hκpos).1
      let hm1:m≤1:=(actualOldNativeSelectedFloorUniformConstants432 step.L (5*step.L+12*P) row.cdfine step.κ hcd hκpos).2.1
      let hB:0≤Bw:=by dsimp [Bw];positivity
      Classical.choose (actualOldNativeCanonicalCovarianceLargeWindowRadius432 step.L m ρ Bw hm hm1 hρ hB)≤r):
    let C:=(Win).cov A
    let Q:=y⁻¹•C⁻¹
    C.PosDef∧Q.PosDef∧(y•Q)*C=1:=by
  let BQ:=3*(5*((step.L+8*P:ℕ):ℝ)+ε)
  let E:=(3*(Fintype.card HistTwo:ℝ)*actualOldHistUniformEllCap432 J κmin row)*
      actualOldNativeLiftGeom432 (actualOldHistUniformContourWidth432 J κmin row/4)*Real.exp lam
  let RF:=(4:ℝ)/(step.L:ℝ)+2
  let RQ:=((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)+2
  let F0:=12*Real.exp (lam*RF)
  let N0:=3*BQ*Real.exp (lam*RQ)
  let K:=Real.sqrt (1/384:ℝ)*(Real.sqrt row.cdfine*F0+E*F0+Real.sqrt step.κ*N0)
  let B:=K*(384*(36*(step.L:ℝ)^4+12))*nativeShellConstant (lam-ρ)
  let m:=actualOldNativeUniformFloorLambda432 step.L (5*step.L+12*P) row.cdfine step.κ
  let Bw:ℝ:=B^2+1
  have hm:0<m:=(actualOldNativeSelectedFloorUniformConstants432 step.L (5*step.L+12*P) row.cdfine step.κ hcd hκpos).1
  have hm1:m≤1:=(actualOldNativeSelectedFloorUniformConstants432 step.L (5*step.L+12*P) row.cdfine step.κ hcd hκpos).2.1
  have hB:0≤Bw:=by dsimp [Bw];positivity
  obtain ⟨hMask,hWeak⟩:=actualOldNativeAllChannelSelectedWeakPaths432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
    a b hδQ sites r tag P hLift ε hε hFpos hsmall hQpos gu αu hαu hαufit hMem hPairU hRootU hLineU
  obtain ⟨hrow,hcol⟩:=actualOldNativeAllChannelCanonicalWeakGram432 (hNM:=hNM)
    T V axialDecode member decode δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen
    J hA hJ κmin hmin hκ hRow P hLift lam ρ ε hρ.le hlamρ hε.le hlamm hδ hsmall hMask hMem hWeak
  have hprop:=(Classical.choose_spec (actualOldNativeAllChannelCanonicalFloorFromWeakPathsActiveCenters432
      (step:=step) row P r0 mem δF δQ hcd hκpos hFpos hsmall hQpos hδQ)).2
  have hL:=(hprop N M hNM T hr0 hm0 (hLift idH) hPeriod TagA TagB Seed axialDecode member decode Cn
    V a b steps v cut sites r tag UF dchart cfrozen χfrozen g α hα hαfit hMem0 hFine hPair hRoot hLine)
  exact actualOldNativeCanonicalCovarianceFromWeightedFloor432 N M step.L sites r tree A step.hL hNM
    m ρ Bw y hm hm1 hρ hB hy hLarge hL hrow hcol

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelCanonicalCovarianceFromBothPaths432
