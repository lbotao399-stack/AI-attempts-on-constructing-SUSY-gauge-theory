import ActualOldNativeCanonicalSelectedRowValueLocal432
import ActualOldNativeCanonicalFullRatioLabelFormulaLocal432
import ActualOldNativeRatioPhysicalReadCover432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology ContDiff
open Filter
open XuGap.ActualReplicaParent851 XuGap.ActualFrameCompletedProjector851 XuGap.ActualSixPhysicalRows851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeFaceSelectorBall851
open XuGap.ActualSelectedWindowMean851 XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualPhysicalWindowResidual851
open XuGap.ActualRepairCompatiblePair851 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeSignedPathStokes948
noncomputable section
variable {N M:ℕ+}
local instance b1ActualRatioFieldLocalN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1ActualRatioFieldLocalM : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Us" => fun h=>actualOldNativeAffineSignedField432 Ubar h
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1ActualRatioFieldLocalNonempty : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ

variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(cut:ℕ)





variable {Seed:Type}[Fintype Seed]
local instance b1ActualRatioFieldLocalMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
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

local instance b1ActualRatioFieldLocalActive:DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites r tree):=Classical.decEq _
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

def actualOldNativeCanonicalRatioRowQueries432(P:ℕ)(z:Col):Finset IR:=by
  classical
  exact Finset.univ.filter (fun rr=>dist (x z) (y rr)≤3*actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P+2*(r/10+2))

def actualOldNativeCanonicalRatioVertexCoarseFieldReads432(P:ℕ)(Ds:ℝ)(z:Col):Finset (Link M.val):=
  (actualOldNativeCanonicalRatioRowQueries432 (step:=step) cut r P z).biUnion
    (actualOldNativeCanonicalRowCoarseValueReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn cut P Ds)

def actualOldNativeCanonicalRatioVertexFrozenFieldReads432(P:ℕ)(z:Col):Finset (Link N.val):=
  (actualOldNativeCanonicalRatioRowQueries432 (M:=M) (step:=step) cut r P z).biUnion
    (actualOldNativeCanonicalRowFrozenValueReads432 (M:=M) (step:=step) cut P)

def actualOldNativeCanonicalRatioCoarseFieldReads432(P:ℕ)(Ds:ℝ)(q:RatioLabel Col Act):Finset (Link M.val):=
  (ratioFullReads loc q).toFinset.biUnion (actualOldNativeCanonicalRatioVertexCoarseFieldReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn cut r P Ds)

def actualOldNativeCanonicalRatioFrozenFieldReads432(P:ℕ)(q:RatioLabel Col Act):Finset (Link N.val):=
  (ratioFullReads loc q).toFinset.biUnion (actualOldNativeCanonicalRatioVertexFrozenFieldReads432 (M:=M) (step:=step) cut r P)

/-- Exact original full ordered ratio label now determined by its own
actual typed coarse/frozen field reads, no numerical L/f equality
callback. Fixed true geometry (same T, tags, tree, selected sites),
true selected good DQ branch admission remains explicit. -/
theorem actualOldNativeCanonicalRatioFieldValueLocal432(P:ℕ)(Ds:ℝ)(q:RatioLabel Col Act)
    (hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))(hr:0≤r)
    (ht:0<v.tc)(hs:0<v.rsel)(hdelay:v.rsel*Real.log (2/v.tc)≤Ds)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hm:∀h:H,∀e:Link M.val,∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=(T h).member d)
    (hGood:∀z∈ratioFullReads loc q,∀rr∈actualOldNativeCanonicalRatioRowQueries432 (step:=step) cut r P z,
      ∀e:Link M.val,∀c:Fin 3,rr.2=.inr (e,c)→sb rr.1 e=true→∀p∈actualOldNativeCanonicalLValueColumns432 (step:=step) cut P rr,
      ∀d:Fin 3,∀ᶠ t:ℝ in 𝓝 0,
      let U:=actualOldPhysicalInsertedField432 (Us rr.1) (t•actualOldDirectFrameInput432 N (actualOldNativeAffineSignedStoredInv432 rr.1 p.1,d))
      rawSiteOK432 (actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T rr.1) axialDecode member decode δF δQ Cn) U e.1∧
      rawSiteOK432 (actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T rr.1) axialDecode member decode δF δQ Cn) U (advance e.1 e.2)∧
      rawBondOK432 (actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T rr.1) axialDecode member decode δF δQ Cn) U a e)
    (hV:∀l∈actualOldNativeCanonicalRatioCoarseFieldReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn cut sites r tag P Ds q,V l=V' l)
    (hUF:∀l∈actualOldNativeCanonicalRatioFrozenFieldReads432 (hNM:=hNM) cut sites r tag P q,UF l=UF' l)
    (β:ℂ)(g:ℝ):
    ratioCoefficient (fullSelectedGram Win A) O (fullSelectedSource Win A) β g loc q=
      ratioCoefficient (fullSelectedGram Win Anew) O (fullSelectedSource Win Anew) β g loc q:=by
  have hRow(z:Col)(hz:z∈ratioFullReads loc q)(rr:IR)(hrr:rr∈actualOldNativeCanonicalRatioRowQueries432 (step:=step) cut r P z):
      (∀p:Col,(A).L rr p=(Anew).L rr p)∧(A).f rr=(Anew).f rr:=by
    exact actualOldNativeCanonicalSelectedRowValueLocal432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen V' UF' P Ds rr hLift ht hs hdelay hδ hsmall (hm rr.1) (hGood z hz rr hrr)
      (fun l hl=>hV l (Finset.mem_biUnion.mpr ⟨z,List.mem_toFinset.mpr hz,Finset.mem_biUnion.mpr ⟨rr,hrr,hl⟩⟩))
      (fun l hl=>hUF l (Finset.mem_biUnion.mpr ⟨z,List.mem_toFinset.mpr hz,Finset.mem_biUnion.mpr ⟨rr,hrr,hl⟩⟩))
  apply actualOldNativeCanonicalFullRatioLabelFormulaLocal432 T V axialDecode member decode δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen T V' UF' P hLift hLift hr β g q
  · intro z hz rr p hrr hp
    exact (hRow z hz rr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hrr⟩)).1 p
  · intro z hz rr hrr
    exact (hRow z hz rr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hrr⟩)).2
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRatioFieldValueLocal432
