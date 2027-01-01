import ActualOldNativeRawBeforeSectorForwardStage432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualChosenSeedSector851 XuGap.ActualRepairCompactAngle851 XuGap.ActualNativeCurvatureChord851
 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativeGroupedPathPrice851
open Matrix MeasureTheory XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851 XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedAffineMask851 XuGap.ActualEnergyOccurrence851 XuGap.ActualSixPhysicalRows851 XuGap.NativeSchwartz XuGap.ActualInnerOwnerRefinement851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance b1OwnerHeldN34W942BareCoreNoChartTreeOriginStageIntBeforeAllFwd : NeZero N.val:=⟨N.ne_zero⟩
local instance b1OwnerHeldM34W942BareCoreNoChartTreeOriginStageIntBeforeAllFwd : NeZero M.val:=⟨M.ne_zero⟩
local instance b1OwnerHeldMetric34W942BareCoreNoChartTreeOriginStageIntBeforeAllFwd : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance b1OwnerHeldNonempty34W942BareCoreNoChartTreeOriginStageIntBeforeAllFwd : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:PS M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:PS M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Qbar"=>rawPredictor432 G Ubar a β hδQ
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "S"=>actualOldDiagonalHistory432 steps
local notation "Xbar"=>registeredOrdinaryInput S step row v Ubar Ubar V Qbar cut
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
variable {Flag:Type}[Fintype Flag][DecidableEq Flag]
variable (flag:Flag→NativeSite M.val)(Bad:Finset Flag)
local notation "sites0"=>generatedSeedSites Xbar step.L flag Sf Sn Bad
variable (tag:PS M.val→FrameOrder)(r:ℝ)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "w"=>fun (_:H)=>(1/384:ℝ)
variable (χ rho:ℝ→ℝ)(δ Wth cchart:ℝ)
variable {Klabel:Type}(selectedK:Finset Klabel)(Xsupport:Klabel→Finset (PS N.val))
local notation "covered"=>actualOldNativeInputCovered432 selectedK Xsupport
local notation "active"=>actualActiveLink sites0 step.L r tree
local notation "PrTy"=>ActualOldNativeOwnerProfileKey432 (RegisteredFace N.val) (RegisteredBond M.val) N.val
local notation "LIK"=>ActualOldNativeReverseLikelihoodKey432 M.val
local notation "Xraw"=> (fun U:Config N.val=>registeredOrdinaryInput S step row v U Ubar V (rawPredictor432 G U a β hδQ) cut)
local notation "Draw"=> (fun U:Config N.val=>actualOldNativeAllChannelMovingEnergy432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut U)
local notation "angleRaw"=> (fun U:Config N.val=>fun e:Link N.val=>angle (U e*(Ubar e)⁻¹))
local notation "preprofileRaw"=> (fun U:Config N.val=>actualOldNativeOwnerPreHaarProfileValue432 (Xraw U) χ rho δ Wth cchart Sf Sn covered
  (actualOldNativeFineBad432 U v.t) active (angleRaw U))
local notation "bare"=>actualOldNativeCanonicalRawBareSource432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
  steps row v cut Sf Sn sites0 tag r χ rho δ Wth cchart selectedK Xsupport
local notation "prechart"=> (fun U:Config N.val=>actualOldNativeOwnerPreChartProfileValue432 (Xraw U) χ δ Wth Sf Sn covered (actualOldNativeFineBad432 U v.t))
local notation "sector"=> (fun U:Config N.val=>actualOldNativeOriginalSectorProduct432 S step row v U Ubar V (rawPredictor432 G U a β hδQ)
  cut Sf Sn χ (δ*v.t) (Wth*v.t))
local notation "reduce"=> (fun U:Config N.val=>actualOldLocalGaugeField432 (actualOldNativeRawLocalTreeGauge432 step hNM tag U) U)
local notation "noChart"=>actualOldNativeCanonicalRawBareNoChart432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
 steps row v cut Sf Sn χ δ Wth selectedK Xsupport

variable (K:ℕ)
local notation "Cchart"=>actualBroadChartC432 step.L K δ Wth
local notation "Rho"=>actualOldNativeOuterChartRho432 χ (Cchart*v.t)
local notation "Achart"=>2*max δ Wth*v.t
local notation "before"=>actualOldNativeRawBeforeSectorChoice432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
 steps row v cut selectedK Xsupport
local notation "Fwd" => (fun (aa:PS M.val→TagA) (bb:Link M.val→TagB) (U:Config N.val) (z:ℂ) =>
  actualOldNativeRawBeforeSectorForward432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn aa bb hδQ
    steps row v cut selectedK Xsupport U z)
local notation "Sliced" => (fun (τ:PS M.val→FrameOrder) (aa:PS M.val→TagA) (bb:Link M.val→TagB) (z:ℂ) =>
  (actualOldNativeTagReferenceProduct432 aa bb:ℂ)*
    (∑sf:Finset (RegisteredFace N.val),∑sn:Finset (RegisteredBond M.val),
      ∫U:Config N.val,actualOldNativeCanonicalRawBareTreeLift432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn aa bb hδQ
        steps row v cut sf sn
        (generatedSeedSites (registeredOrdinaryInput S step row v Ubar Ubar V (rawPredictor432 G Ubar aa bb hδQ) cut)
          step.L flag sf sn Bad)
        τ r χ Rho δ Wth Cchart selectedK Xsupport U z ∂linkMeasure N.val))
/-- Keep the independent actual tree tag fixed while summing every
physical forward site and conditional-bond label. Only the raw
original integrals are summed; selected covariance can change later. -/
theorem actualOldNativeRawAllForwardFixedTreeStage432(βc:ℂ)(τ:PS M.val→FrameOrder)
    (hF:0<δF)(hFsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hδ:0<δ)(hW:0<Wth)(ht:0<v.t)
    (htsmall:v.t≤actualBroadChartT432 step.L K δ Wth δF)
    (hχ:∀z,4≤z→χ z=0)(hχone:∀z≤1,χ z=1)
    (hχB:Measurable χ)(hχb:∀s,0≤χ s∧χ s≤1)
    (hK:4*step.L≤K)(hL2:2≤step.L)(hPeriod:2*(2*step.L+2*K+2)+2<N.val)
    (hLift:∀u:I,(canonicalRoute ((T idH).lift u)).length≤K)
    (hPair:∀u j0 o,(actualOrderedLiftRoute o ((T idH).lift j0-(T idH).lift u)).length≤K)
    (hRoot:∀u o,(actualOrderedLiftRoute o ((T idH).lift u)).length≤K)
    (hFineRadius:((3+(2*step.L+2*K+4)/step.L:ℕ):ℝ)≤10*r)
    (hNoiseRadius:(6:ℝ)≤10*r):
    (∫U:Config N.val,∑aa:PS M.val→TagA,∑bb:Link M.val→TagB,Fwd aa bb U βc ∂linkMeasure N.val)=
      ∑aa:PS M.val→TagA,∑bb:Link M.val→TagB,Sliced τ aa bb βc:=by
  classical
  have h (aa:PS M.val→TagA)(bb:Link M.val→TagB) :=
    actualOldNativeRawBeforeSectorForwardStageIntegral432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn aa bb hδQ
      steps row v cut flag Bad τ r χ δ Wth selectedK Xsupport K βc hF hFsmall hδ hW ht htsmall hχ hχone hχB hχb
      hK hL2 hPeriod hLift hPair hRoot hFineRadius hNoiseRadius
  rw [integral_finset_sum _ (fun aa _=>integrable_finset_sum _ (fun bb _=>(h aa bb).1))]
  apply Finset.sum_congr rfl
  intro aa _
  rw [integral_finset_sum _ (fun bb _=>(h aa bb).1)]
  apply Finset.sum_congr rfl
  intro bb _
  exact (h aa bb).2
/-- Independent product tree reference law, with its exact unit mass
stated explicitly. Frame and bond reference tags are not identified
with the independently selected tree tag. -/
theorem actualOldNativeRawAllForwardTreeAverageStage432(βc:ℂ)
    (treeWeight:(PS M.val→FrameOrder)→ℝ)
    (hTreeWeight:∑τ,treeWeight τ=1)
    (hF:0<δF)(hFsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hδ:0<δ)(hW:0<Wth)(ht:0<v.t)
    (htsmall:v.t≤actualBroadChartT432 step.L K δ Wth δF)
    (hχ:∀z,4≤z→χ z=0)(hχone:∀z≤1,χ z=1)
    (hχB:Measurable χ)(hχb:∀s,0≤χ s∧χ s≤1)
    (hK:4*step.L≤K)(hL2:2≤step.L)(hPeriod:2*(2*step.L+2*K+2)+2<N.val)
    (hLift:∀u:I,(canonicalRoute ((T idH).lift u)).length≤K)
    (hPair:∀u j0 o,(actualOrderedLiftRoute o ((T idH).lift j0-(T idH).lift u)).length≤K)
    (hRoot:∀u o,(actualOrderedLiftRoute o ((T idH).lift u)).length≤K)
    (hFineRadius:((3+(2*step.L+2*K+4)/step.L:ℕ):ℝ)≤10*r)
    (hNoiseRadius:(6:ℝ)≤10*r):
    (∫U:Config N.val,∑aa:PS M.val→TagA,∑bb:Link M.val→TagB,Fwd aa bb U βc ∂linkMeasure N.val)=
      ∑τ:PS M.val→FrameOrder,(treeWeight τ:ℂ)*
        (∑aa:PS M.val→TagA,∑bb:Link M.val→TagB,Sliced τ aa bb βc):=by
  classical
  let raw:=∫U:Config N.val,∑aa:PS M.val→TagA,∑bb:Link M.val→TagB,Fwd aa bb U βc ∂linkMeasure N.val
  have h (τ:PS M.val→FrameOrder):raw=∑aa:PS M.val→TagA,∑bb:Link M.val→TagB,Sliced τ aa bb βc:=
    actualOldNativeRawAllForwardFixedTreeStage432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn hδQ
      steps row v cut flag Bad r χ δ Wth selectedK Xsupport K βc τ hF hFsmall hδ hW ht htsmall hχ hχone hχB hχb
      hK hL2 hPeriod hLift hPair hRoot hFineRadius hNoiseRadius
  change raw=_
  simp_rw [←h]
  rw [←Finset.sum_mul,←Complex.ofReal_sum,hTreeWeight,Complex.ofReal_one,one_mul]
/-- Actual independent reference law on the physical block tree tags,
one order per block. The per-block admissible law can be any fixed
reflection/permutation invariant probability; this algebra requires
only unit mass, not symmetry. -/
def actualOldNativePhysicalTreeReferenceProduct432
    (treeLaw:PS M.val→FrameOrder→ℝ)(τ:PS M.val→FrameOrder):ℝ :=
  ∏x:PS M.val,treeLaw x (τ x)

theorem actualOldNativePhysicalTreeReferenceNonneg432
    (treeLaw:PS M.val→FrameOrder→ℝ)(h:∀x o,0≤treeLaw x o)(τ:PS M.val→FrameOrder):
    0≤actualOldNativePhysicalTreeReferenceProduct432 treeLaw τ:=by
  exact Finset.prod_nonneg (fun x _=>h x (τ x))

theorem actualOldNativePhysicalTreeReferenceUnit432
    (treeLaw:PS M.val→FrameOrder→ℝ)(h:∀x,∑o:FrameOrder,treeLaw x o=1):
    ∑τ,actualOldNativePhysicalTreeReferenceProduct432 treeLaw τ=1:=by
  classical
  unfold actualOldNativePhysicalTreeReferenceProduct432
  rw [←Fintype.prod_sum]
  simp_rw [h]
  simp
/-- Original independent block tree product, with its literal
per-block probability law. Its unit mass is proved above, so the
joint raw integral does not use an independent tree normalization. -/
theorem actualOldNativeRawAllForwardTreeProductStage432(βc:ℂ)
    (treeLaw:PS M.val→FrameOrder→ℝ)(hTree:∀x,∑o:FrameOrder,treeLaw x o=1)
    (hF:0<δF)(hFsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hδ:0<δ)(hW:0<Wth)(ht:0<v.t)
    (htsmall:v.t≤actualBroadChartT432 step.L K δ Wth δF)
    (hχ:∀z,4≤z→χ z=0)(hχone:∀z≤1,χ z=1)
    (hχB:Measurable χ)(hχb:∀s,0≤χ s∧χ s≤1)
    (hK:4*step.L≤K)(hL2:2≤step.L)(hPeriod:2*(2*step.L+2*K+2)+2<N.val)
    (hLift:∀u:I,(canonicalRoute ((T idH).lift u)).length≤K)
    (hPair:∀u j0 o,(actualOrderedLiftRoute o ((T idH).lift j0-(T idH).lift u)).length≤K)
    (hRoot:∀u o,(actualOrderedLiftRoute o ((T idH).lift u)).length≤K)
    (hFineRadius:((3+(2*step.L+2*K+4)/step.L:ℕ):ℝ)≤10*r)
    (hNoiseRadius:(6:ℝ)≤10*r):
    (∫U:Config N.val,∑aa:PS M.val→TagA,∑bb:Link M.val→TagB,Fwd aa bb U βc ∂linkMeasure N.val)=
      ∑τ:PS M.val→FrameOrder,(actualOldNativePhysicalTreeReferenceProduct432 treeLaw τ:ℂ)*
        (∑aa:PS M.val→TagA,∑bb:Link M.val→TagB,Sliced τ aa bb βc):=
  actualOldNativeRawAllForwardTreeAverageStage432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn hδQ
    steps row v cut flag Bad r χ δ Wth selectedK Xsupport K βc
    (actualOldNativePhysicalTreeReferenceProduct432 treeLaw)
    (actualOldNativePhysicalTreeReferenceUnit432 treeLaw hTree)
    hF hFsmall hδ hW ht htsmall hχ hχone hχB hχb
    hK hL2 hPeriod hLift hPair hRoot hFineRadius hNoiseRadius

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawAllForwardFixedTreeStage432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawAllForwardTreeAverageStage432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalTreeReferenceNonneg432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalTreeReferenceUnit432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawAllForwardTreeProductStage432
