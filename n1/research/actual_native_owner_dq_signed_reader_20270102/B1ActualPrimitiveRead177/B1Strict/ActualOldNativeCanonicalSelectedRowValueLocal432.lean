import ActualOldNativeAllChannelRawLValueLocal432
import ActualOldNativeAllChannelRawOffsetValueLocal432
import ActualOldNativeCanonicalFrozenVecValueLocal432
import ActualOldNativeCanonicalRowSupportRadius432
import ActualOldNativeGeneratedNoiseSelectorFixed432
import ActualOldNativeSelectedAffineValueAssembly432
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
open XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
open XuGap.ActualRepairCompatiblePair851 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeSignedPathStokes948
noncomputable section
variable {N M:ℕ+}
local instance b1SelectedValueLocalN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1SelectedValueLocalM : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Us" => fun h=>actualOldNativeAffineSignedField432 Ubar h
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1SelectedValueLocalNonempty : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ

variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(cut:ℕ)





variable {Seed:Type}[Fintype Seed]
local instance b1SelectedValueLocalMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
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

local instance b1SelectedValueLocalActive:DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites r tree):=Classical.decEq _
local notation "A"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen

variable (V':Config M.val)(UF':Config N.val)
local notation "Anew"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V' axialDecode member decode
    δF δQ Cn a b hδQ steps row v cut sites r tag UF' dchart cfrozen χfrozen
local notation "rawLV"=>(actualOldNativeAllChannelRawL432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v V cut)
local notation "rawLW"=>(actualOldNativeAllChannelRawL432 (hNM:=hNM) T V' axialDecode member decode δF δQ Cn a b hδQ steps row v V' cut)
local notation "rawFV"=>(actualOldNativeAllChannelRawOffset432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v V cut)
local notation "rawFW"=>(actualOldNativeAllChannelRawOffset432 (hNM:=hNM) T V' axialDecode member decode δF δQ Cn a b hδQ steps row v V' cut)
local notation "frV"=>(actualOldNativeCanonicalFrozenVec432 step.L sites r tree V UF dchart cfrozen v.t χfrozen)
local notation "frW"=>(actualOldNativeCanonicalFrozenVec432 step.L sites r tree V' UF' dchart cfrozen v.t χfrozen)
local notation "IR"=>ActualOldNativeAllChannelInputRow432 N M
local notation "x"=>actualOldNativePhysicalColumnAnchor432 N M step.L
local notation "y"=>actualOldNativeAllChannelRowAnchor432 N M step.L
set_option maxHeartbeats 3000000

def actualOldNativeCanonicalLValueColumns432 (P:ℕ)(rr:IR):Finset Col:=by
  classical
  exact Finset.univ.filter (fun q=>dist (y rr) (x q)≤actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P)

def actualOldNativeCanonicalRowCoarseValueReads432(P:ℕ)(Ds:ℝ)(rr:IR):Finset (Link M.val):=
  actualOldNativeRawOffsetCoarseValueReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn cut Ds rr∪
    (actualOldNativeCanonicalLValueColumns432 (step:=step) cut P rr).biUnion (fun q=>
      insert (physicalParent (m:=M.val) step.L q.1.1,q.1.2)
      (actualOldNativeRawLCoarseValueReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn cut rr q))

def actualOldNativeCanonicalRowFrozenValueReads432(P:ℕ)(rr:IR):Finset (Link N.val):=
  (actualOldNativeCanonicalLValueColumns432 (step:=step) cut P rr).image Prod.fst

theorem actualOldNativeCanonicalSelectedRowValueLocal432(P:ℕ)(Ds:ℝ)(rr:IR)
    (hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))
    (ht:0<v.tc)(hs:0<v.rsel)(hdelay:v.rsel*Real.log (2/v.tc)≤Ds)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hm:∀e:Link M.val,∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=(T rr.1).member d)
    (hGood:∀e:Link M.val,∀c:Fin 3,rr.2=.inr (e,c)→sb rr.1 e=true→∀q∈actualOldNativeCanonicalLValueColumns432 (step:=step) cut P rr,
      ∀d:Fin 3,∀ᶠ t:ℝ in 𝓝 0,
      let U:=actualOldPhysicalInsertedField432 (Us rr.1) (t•actualOldDirectFrameInput432 N (actualOldNativeAffineSignedStoredInv432 rr.1 q.1,d))
      rawSiteOK432 (actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T rr.1) axialDecode member decode δF δQ Cn) U e.1∧
      rawSiteOK432 (actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T rr.1) axialDecode member decode δF δQ Cn) U (advance e.1 e.2)∧
      rawBondOK432 (actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T rr.1) axialDecode member decode δF δQ Cn) U a e)
    (hV:∀l∈actualOldNativeCanonicalRowCoarseValueReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn cut P Ds rr,V l=V' l)
    (hUF:∀l∈actualOldNativeCanonicalRowFrozenValueReads432 (step:=step) cut P rr,UF l=UF' l):
    (∀q:Col,(A).L rr q=(Anew).L rr q)∧(A).f rr=(Anew).f rr:=by
  classical
  let B:=actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P
  let C:=actualOldNativeCanonicalLValueColumns432 (step:=step) cut P rr
  let sel:=match rr.2 with | .inl (f,_,_)=>sf rr.1 f | .inr (e,_)=>sb rr.1 e
  have hsel:sel=(match rr.2 with | .inl (f,_,_)=>sf rr.1 f | .inr (e,_)=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V' sites r tree rr.1 e):=by
    unfold sel
    cases rr.2 with
    | inl f=>rfl
    | inr e=>exact actualOldNativeAffineSelectNoiseFixed432 (hNM:=hNM) T V V' sites r tree rr.1 e.1
  have hNewL(q:Col):(Anew).L rr q=if sel then rawLW rr q else 0:=by
    change (if (match rr.2 with | .inl (f,_,_)=>sf rr.1 f | .inr (e,_)=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V' sites r tree rr.1 e) then rawLW rr q else 0)=_
    rw [hsel]
  have hNewf:(Anew).f rr=if sel then rawFW rr+∑q,rawLW rr q*frW q else 0:=by
    change (if (match rr.2 with | .inl (f,_,_)=>sf rr.1 f | .inr (e,_)=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V' sites r tree rr.1 e) then rawFW rr+∑q,rawLW rr q*frW q else 0)=_
    rw [hsel]
  have hOldL(q:Col):(A).L rr q=if sel then rawLV rr q else 0:=rfl
  have hOldf:(A).f rr=if sel then rawFV rr+∑q,rawLV rr q*frV q else 0:=rfl
  have hraw(hsel0:sel=true)(q:Col)(hq:q∈C):rawLV rr q=rawLW rr q:=by
    apply actualOldNativeAllChannelRawLValueLocal432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ V V' steps row v cut rr q hδ hsmall hm
    · intro e c he
      have hh:sb rr.1 e=true:=by simpa [sel,he] using hsel0
      exact hGood e c he hh q hq
    · intro l hl
      exact hV l (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_insert_of_mem hl⟩))
  have hfr(q:Col)(hq:q∈C):frV q=frW q:=
    actualOldNativeCanonicalFrozenVecValueLocal432 step.L sites r tree V V' UF UF' dchart cfrozen v.t χfrozen q
      (hUF _ (Finset.mem_image.mpr ⟨q,hq,rfl⟩))
      (hV _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_insert_self _ _⟩)))
  have hout(q:Col)(hq:q∉C):(A).L rr q=0∧(Anew).L rr q=0:=by
    have hd:B<dist (y rr) (x q):=by
      apply lt_of_not_ge
      intro hh
      exact hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    exact ⟨actualOldNativeCanonicalRowOutsideRadius432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen P hLift rr q hd,
      actualOldNativeCanonicalRowOutsideRadius432 (hNM:=hNM) T V' axialDecode member decode δF δQ Cn a b hδQ steps row v cut sites r tag UF' dchart cfrozen χfrozen P hLift rr q hd⟩
  have hf:=actualOldNativeAllChannelRawOffsetValueLocal432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ V V' steps row v cut rr Ds ht hs hdelay
    (fun l hl=>hV l (Finset.mem_union_left _ hl))
  exact actualOldNativeSelectedAffineValueAssembly432 A Anew rr C sel (rawLV rr) (rawLW rr) (rawFV rr) (rawFW rr) frV frW
    hOldL hNewL hOldf hNewf hraw hfr hout hf

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalSelectedRowValueLocal432
