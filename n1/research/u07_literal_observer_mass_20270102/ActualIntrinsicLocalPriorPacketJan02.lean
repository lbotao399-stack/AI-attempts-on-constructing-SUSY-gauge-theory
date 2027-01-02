import ActualIntrinsicLocalPriorCompleteQueryJan02
import ActualExplicitGlobalGuardPacketsJan02

/-! Bind actual local recomputed E/K guards and rare variants
to the original full current affine read/geometry packet,
with complete remote/mask seed and held Bad dependencies.
Only actual physical local numbered keys; no outside GB.
No extra numerical factor for the new query packet. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPredictorTrueMean851 XuGap.ActualRepairReferenceCell851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{Read I J Seed E K Ticket:Type}
 [Fintype I][Nonempty I][DecidableEq I][Fintype J][Nonempty J][DecidableEq J]
 [Fintype Seed][Fintype E][DecidableEq E][DecidableEq K][DecidableEq Ticket]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "NS"=>Slot M.val
variable [LinearOrder NS][LinearOrder (SignedSlot NS)][DecidableEq NS]
variable (D SLog:PathMatrix NS NS)
local instance : Fintype (ActualPostGraphKey D):=by
  letI:∀i j:NS,Fintype (D.Path i j):=D.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SLog):=by
  letI:∀i:NS,Fintype (SLog.Path i i):=fun i=>SLog.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable (mult:ActualStageExponentKey D SLog E→ℕ)
variable (S:ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
local notation "C"=>S.template.common
local notation "Tree"=>S.tree
variable (V:Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V)
variable (v:ActualPhysicalRowScalars)(cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "Act"=>ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r Tree
local notation "Owner"=>originalFullSeedComponent851 sites r
local instance : DecidableEq Owner:=Classical.decEq _
variable (Bset:Finset Owner)(Kset:Finset K)(O:Finset Ticket)
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
local notation "Key"=>ActualSelectedGasKey Bank
local notation "Copy"=>Σe:E,Fin(mult (.inl e))
local notation "Packet"=>ActualOldCurrentReadPacket432 N.val M.val Act
variable (Xseed:Input (n:=N.val)(m:=M.val)(F:=RegisteredFace N.val)(B:=RegisteredBond M.val)
  (C:=RegisteredFace M.val)(K:=RegisteredComplement M.val))
variable (baseRecipe:ActualExplicitPriorGuardRecipeJan02 (N:=N)(K:=K) (fun e:E=>mult (.inl e)))
variable (remoteRoster:ActualOldWholeSiteRemoteRead432 (N:=N)(M:=M) (fun e:E=>mult (.inl e)))
variable (FullRaw OrbitRaw:Copy→Finset (Link N.val))
variable (KRaw:K→Finset (Link N.val))
variable (chooseCompanion:Copy→Bool)
local notation "Recipe"=>explicitWholeSiteRecipeJan02 (fun e:E=>mult (.inl e)) baseRecipe
  C.gaugeStep.L sites r Tree remoteRoster chooseCompanion FullRaw
local notation "R0"=>explicitWholeSiteFullRemoteRosterJan02 (fun e:E=>mult (.inl e)) Tree remoteRoster FullRaw
local notation "P0"=>actualExplicitMasterGuardReadPacketJan02 S V T v cut sites r
variable (baseZ:Key→Finset Act)

def actualIntrinsicLocalPriorNumericPacketJan02(k:Key):Packet:=by
  classical
  let P:=Recipe
  let B:Packet:={z:=baseZ k}
  exact match actualOldComponentInheritedRole432 D SLog mult Bset Kset O k with
  | some (.inl e)=>
    let rare:=if chooseCompanion e then
      ((FullRaw e).filter (fun a=>actualActiveLink sites C.gaugeStep.L r Tree a=true)) else ∅
    let R:=P0 (P.Ehard e∪P.Eint e∪rare)
      (ActualExplicitPriorGuardRecipeJan02.EGateRaw (fun a:E=>mult (.inl a)) P e∪FullRaw e)
    let O:=P0 (actualOldWholeSiteActualRegularInputs432 C.gaugeStep.L sites r Tree OrbitRaw e) (OrbitRaw e)
    actualOldCurrentReadPacketUnion432 (actualOldCurrentReadPacketUnion432 B R) O
  | some (.inr (.inr q))=>
    actualOldCurrentReadPacketUnion432 B
      (P0 (P.Khard q) (ActualExplicitPriorGuardRecipeJan02.KGateRaw (fun a:E=>mult (.inl a)) P q))
  | _=>B

/-- Exact local mask query from all complete physical prior
arguments. In E use original R0 CompleteRemote and separate
orbit tests. In K use the real complete physical K raw list.
No iterative enlargement from graph support. -/
def actualIntrinsicLocalPriorMaskQueryJan02(k:Key):Finset (NativeSite M.val)×Finset (Link N.val):=
  match actualOldComponentInheritedRole432 D SLog mult Bset Kset O k with
  | some (.inl e)=>
    (actualIntrinsicPriorECompleteQueryJan02 C.gaugeStep r (fun a:E=>mult (.inl a)) R0 e (FullRaw e) (OrbitRaw e),
      actualIntrinsicPriorERemoteTestLinksJan02 C.gaugeStep r (fun a:E=>mult (.inl a)) R0 e (FullRaw e) (OrbitRaw e))
  | some (.inr (.inr q))=>
    (actualIntrinsicPriorArgumentQueryJan02 C.gaugeStep r (KRaw q),KRaw q)
  | _=>(∅,∅)

/-- True local complete packet and graph support before final
own-window closure. Numerical E/K and rare factors unchanged;
the mask query adds only the original coarse Bad face reads
and exact original parent tree tags. -/
def actualIntrinsicLocalCompletePriorPacketJan02(k:Key):Packet:=
  let Q:=actualIntrinsicLocalPriorMaskQueryJan02 D SLog mult S sites r Bset Kset O
    remoteRoster FullRaw OrbitRaw KRaw k
  actualOldCurrentReadPacketUnion432
    (actualIntrinsicLocalPriorNumericPacketJan02 D SLog mult S V T v cut sites r Bset Kset O
      baseRecipe remoteRoster FullRaw OrbitRaw chooseCompanion baseZ k)
    (actualIntrinsicPriorQueryPacketJan02 (I:=Act) C.gaugeStep Q.1 Q.2)

def actualIntrinsicLocalCompletePriorSupportJan02(k:Key):Finset (NativeSite M.val):=
  let Q:=actualIntrinsicLocalPriorMaskQueryJan02 D SLog mult S sites r Bset Kset O
    remoteRoster FullRaw OrbitRaw KRaw k
  let H:=actualIntrinsicPriorQuerySupportJan02 C.gaugeStep Xseed Q.1 Q.2
  match actualOldComponentInheritedRole432 D SLog mult Bset Kset O k with
  | some (.inl e)=>H∪explicitWholeSiteCompleteRemoteSupportJan02
      (fun a:E=>mult (.inl a)) C.gaugeStep.L r Tree remoteRoster FullRaw e
  | some (.inr (.inr q))=>H∪(baseRecipe.KSupport q).image
    (nativeCenteredParent (m:=M.val) C.gaugeStep.L)
  | _=>H

end
end Step17Source.Occupied.Marked
