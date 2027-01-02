import ActualOldNativeCanonicalRatioFieldReadRadius432
import ActualOldNativeDetSelectedLabelFormulaLocal432
import ActualOldNativeDetPhysicalReadCover432
import ActualOldNativeSameTagEmptyFlatWeightedGram432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology ContDiff
open Filter
open XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualReplicaParent851 XuGap.ActualFrameCompletedProjector851 XuGap.ActualSixPhysicalRows851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeFaceSelectorBall851
open XuGap.ActualSelectedWindowMean851 XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualPhysicalWindowResidual851
open XuGap.ActualRepairCompatiblePair851 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeSignedPathStokes948
noncomputable section
variable {N M:ℕ+}
local instance b1DetCoverFieldValueN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1DetCoverFieldValueM : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Us" => fun h=>actualOldNativeAffineSignedField432 Ubar h
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1DetCoverFieldValueNonempty : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ

variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(cut:ℕ)





variable {Seed:Type}[Fintype Seed]
local instance b1DetCoverFieldValueMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tag:XuGap.ActualFiniteSU2OverlapU01.Site M.val→FrameOrder)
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

local instance b1DetCoverFieldValueActive:DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites r tree):=Classical.decEq _
local notation "A"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen

variable (V':Config M.val)(UF':Config N.val)
local notation "Anew"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V' axialDecode member decode
    δF δQ Cn a b hδQ steps row v cut sites r tag UF' dchart cfrozen χfrozen
local notation "IR"=>ActualOldNativeAllChannelInputRow432 N M
local notation "x"=>actualOldNativePhysicalColumnAnchor432 N M step.L
local notation "y"=>actualOldNativeAllChannelRowAnchor432 N M step.L
set_option maxHeartbeats 3000000

local notation "Act"=>ActualOldOrdinaryActiveCol432 N M step.L sites r tree
local notation "loc"=>(Function.Embedding.mk Subtype.val Subtype.val_injective:Act↪Col)
local notation "O"=>actualOldReversePhysicalAllWindows432 (N:=N) step.L r

local notation "Aflat"=>actualOldNativeSameTagEmptyFlatGram432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ steps row v cut tag r dchart cfrozen χfrozen
theorem actualOldNativeCanonicalDetCoverFieldValueLocal432(P b0:ℕ)(Ds:ℝ)(q:ActualFirstPhysicalDeterminantLabel432 (Link N.val))
    (hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))(hr:0≤r)(hOdd:step.L%2=1)
    (hBall:let B:=actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P
      3*B+2*(r/10+2)+actualOldNativeCanonicalRowFieldValueRadius432 step cut P Ds B≤(b0:ℝ))
    (ht:0<v.tc)(hs:0<v.rsel)(hdelay:v.rsel*Real.log (2/v.tc)≤Ds)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hm:∀h:H,∀e:Link M.val,∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=(T h).member d)
    (hGood:∀z∈actualFirstPhysicalDeterminantReads432 q,∀rr∈actualOldNativeCanonicalRatioRowQueries432 (step:=step) cut r P z,
      ∀e:Link M.val,∀c:Fin 3,rr.2=.inr (e,c)→sb rr.1 e=true→∀p∈actualOldNativeCanonicalLValueColumns432 (step:=step) cut P rr,
      ∀d:Fin 3,∀ᶠ t:ℝ in 𝓝 0,
      let U:=actualOldPhysicalInsertedField432 (Us rr.1) (t•actualOldDirectFrameInput432 N (actualOldNativeAffineSignedStoredInv432 rr.1 p.1,d))
      rawSiteOK432 (actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T rr.1) axialDecode member decode δF δQ Cn) U e.1∧
      rawSiteOK432 (actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T rr.1) axialDecode member decode δF δQ Cn) U (advance e.1 e.2)∧
      rawBondOK432 (actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T rr.1) axialDecode member decode δF δQ Cn) U a e)
    (hV:∀e:Link M.val,toNativeSite e.1∈actualOldNativeDetReadSiteSupport432 N M step.L b0 q→V e=V' e)
    (hUF:∀e:Link N.val,nativeCenteredParent (m:=M.val) step.L e.1∈actualOldNativeDetReadSiteSupport432 N M step.L b0 q→UF e=UF' e):
    actualFirstPhysicalDeterminantNegativeLog432 (fullSelectedGram Win A) Aflat O O q=
      actualFirstPhysicalDeterminantNegativeLog432 (fullSelectedGram Win Anew) Aflat O O q:=by
  classical
  let B:=actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P
  let S:=r/10+2
  have hB:0≤B:=by
    unfold B actualOldNativeCanonicalRowSupportRadius432
    apply le_trans _ (le_max_left _ _)
    positivity
  have hS:0≤S:=by unfold S;linarith
  have hO:∀i j:Col,j∈(O).patch i→dist (x i) (x j)≤S:=
    fun i j hj=>actualOldNativeOwnWindowInterior432 N M step.L step.hL hNM r hr i j hj
  have hA:∀rr p,B<dist (y rr) (x p)→(A).L rr p=0:=
    fun rr p h=>actualOldNativeCanonicalRowOutsideRadius432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ
      steps row v cut sites r tag UF dchart cfrozen χfrozen P hLift rr p h
  have hA':∀rr p,B<dist (y rr) (x p)→(Anew).L rr p=0:=
    fun rr p h=>actualOldNativeCanonicalRowOutsideRadius432 (hNM:=hNM) T V' axialDecode member decode δF δQ Cn a b hδQ
      steps row v cut sites r tag UF' dchart cfrozen χfrozen P hLift rr p h
  have hc(z:Col)(hz:z∈actualFirstPhysicalDeterminantReads432 q)(u:NativeSite M.val)(hu:dist (x z) u≤(b0:ℝ)):
      u∈actualOldNativeDetReadSiteSupport432 N M step.L b0 q:=by
    apply (actualOldNativeDetReadSiteCover432 N M step.L b0 q u).2
    refine ⟨z,hz,?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [dist_comm] at hu
    change (nativeSupDist u (x z):ℝ)≤(b0:ℝ) at hu
    exact_mod_cast hu
  have hRow(z:Col)(hz:z∈actualFirstPhysicalDeterminantReads432 q)(rr:IR)
      (hrr:rr∈actualOldNativeCanonicalRatioRowQueries432 (step:=step) cut r P z):
      (∀p:Col,(A).L rr p=(Anew).L rr p)∧(A).f rr=(Anew).f rr:=by
    apply actualOldNativeCanonicalSelectedRowValueLocal432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen V' UF' P Ds rr hLift ht hs hdelay hδ hsmall (hm rr.1) (hGood z hz rr hrr)
    · intro e he
      have hv:=actualOldNativeCanonicalRatioVertexCoarseFieldReadRadius432 (hNM:=hNM) T axialDecode member decode δF δQ Cn cut r P Ds hOdd hLift z e (Finset.mem_biUnion.mpr ⟨rr,hrr,he⟩)
      exact hV e (hc z hz _ (hv.trans hBall))
    · intro e he
      have hf:=actualOldNativeCanonicalRatioVertexFrozenFieldReadRadius432 (step:=step) cut r P z e (Finset.mem_biUnion.mpr ⟨rr,hrr,he⟩)
      have hBcap:B≤actualOldNativeCanonicalRowFieldValueRadius432 step cut P Ds B:=le_max_left _ _
      change 3*B+2*(r/10+2)+actualOldNativeCanonicalRowFieldValueRadius432 step cut P Ds B≤(b0:ℝ) at hBall
      change dist (x z) (nativeCenteredParent (m:=M.val) step.L e.1)≤3*B+2*(r/10+2)+B at hf
      exact hUF e (hc z hz _ (by linarith))
  apply actualOldNativeDetSelectedLabelFormulaLocal432 Win A Anew Aflat O O y x B S hB hS hO hA hA' q
  intro z hz rr p hrr hp
  exact (hRow z hz rr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hrr⟩)).1 p
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalDetCoverFieldValueLocal432
