import ActualExplicitGaugeMasterReadsJan02
import ActualExplicitPriorGuardUsedRecipeJan02
import ActualExplicitGlobalBranchRegistryJan02

/-! Literal complete global E/K guard and rare profiles:
previously the direct compiler populated only k∈c.val.
Before a component exists use the actual full global numbered
role and the actual structural branch Recipe, with all genuine
600r queries and E/K hard/interaction/rare argument records.
No unselected-component fallback, no numerical Used proof.
Source-only pending native replay. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPredictorTrueMean851 XuGap.ActualRepairReferenceCell851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
variable {N M:ℕ+}{Read Key0 J I Seed E K Optional Chart:Type}
  [Fintype I][Nonempty I][DecidableEq I][Fintype J][Nonempty J][DecidableEq J]
  [Fintype Seed][Fintype E][DecidableEq E][DecidableEq K][DecidableEq Optional]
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
variable (v:ActualPhysicalRowScalars)
variable (cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "Act"=>ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r Tree
local notation "w0"=>actualOldOrdinaryNativeWindows432 N M C.gaugeStep.L sites r Tree
local notation "Owner"=>originalFullSeedComponent851 sites r
local instance : DecidableEq Owner:=Classical.decEq _
local notation "Bset"=>actualOldGlobalFullOwnerRoster432 sites r
variable (Kset:Finset K)(O:Finset Optional)
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
local notation "Key"=>ActualSelectedGasKey Bank
local notation "Copy"=>Σe:E,Fin (mult (.inl e))
local notation "Packet"=>ActualOldCurrentReadPacket432 N.val M.val Act

/-- Literal original whole-link color block and its complete
affine current column/window closure, shared by all E/K and
rare default arguments. No actual Gaussian value enters. -/
def actualExplicitMasterGuardReadPacketJan02
    (es rs:Finset (Link N.val)):Packet:=
  let cols:=es.product (Finset.univ:Finset (Fin 3))
  let zs:=actualOldCurrentPhysicalCoordinateUsed432 w0 es
  cols.toList.foldl (fun acc k=>actualOldCurrentReadPacketUnion432 acc
    (actualOldAffineColumnFullCurrent432 T C.cutC cut sites r Tree v.tc v.rsel w0 k))
    ({raw:=rs,columns:=cols,z:=zs}:Packet)

theorem actualExplicitMasterGuardZContainsJan02
    (es rs:Finset (Link N.val))(i:Act)(hi:(w0.loc i).1∈es):
    i∈(actualExplicitMasterGuardReadPacketJan02 S V T v cut sites r es rs).z:=by
  classical
  unfold actualExplicitMasterGuardReadPacketJan02
  let cols:=es.product (Finset.univ:Finset (Fin 3))
  let P:Packet:={raw:=rs,columns:=cols,z:=actualOldCurrentPhysicalCoordinateUsed432 w0 es}
  have hP:i∈P.z:=(actualOldUsedCoordinates_mem432 w0 es i).mpr hi
  change i∈(cols.toList.foldl (fun acc k=>actualOldCurrentReadPacketUnion432 acc
    (actualOldAffineColumnFullCurrent432 T C.cutC cut sites r Tree v.tc v.rsel w0 k)) P).z
  have hfold:∀(Q:Packet)(l:List (Link N.val×Fin 3)),Q.z⊆
      (l.foldl (fun acc k=>actualOldCurrentReadPacketUnion432 acc
        (actualOldAffineColumnFullCurrent432 T C.cutC cut sites r Tree v.tc v.rsel w0 k)) Q).z:=by
    intro Q l
    induction l generalizing Q with
    | nil=>exact Finset.Subset.rfl
    | cons j l ih=>exact Finset.subset_union_left.trans (ih _)
  exact hfold P _ hP

/-- The actual original raw predicate arguments are retained
by the same finite affine source fold (not only explicit Z). -/
theorem actualExplicitMasterGuardRawContainsJan02
    (es rs:Finset (Link N.val)):
    rs⊆(actualExplicitMasterGuardReadPacketJan02 S V T v cut sites r es rs).raw:=by
  classical
  unfold actualExplicitMasterGuardReadPacketJan02
  let cols:=es.product (Finset.univ:Finset (Fin 3))
  let P:Packet:={raw:=rs,columns:=cols,z:=actualOldCurrentPhysicalCoordinateUsed432 w0 es}
  have hfold:∀(Q:Packet)(l:List (Link N.val×Fin 3)),Q.raw⊆
      (l.foldl (fun acc k=>actualOldCurrentReadPacketUnion432 acc
        (actualOldAffineColumnFullCurrent432 T C.cutC cut sites r Tree v.tc v.rsel w0 k)) Q).raw:=by
    intro Q l
    induction l generalizing Q with
    | nil=>exact Finset.Subset.rfl
    | cons j l ih=>exact Finset.subset_union_left.trans (ih _)
  exact hfold P _

variable (baseRecipe:ActualExplicitPriorGuardRecipeJan02 (N:=N)(K:=K) (fun e:E=>mult (.inl e)))
variable (remoteRoster:ActualOldWholeSiteRemoteRead432 (N:=N)(M:=M) (fun e:E=>mult (.inl e)))
variable (chooseCompanion:Copy→Bool)(FullRaw:Copy→Finset (Link N.val))
local notation "Recipe"=>explicitWholeSiteRecipeJan02 (fun e:E=>mult (.inl e))
  baseRecipe C.gaugeStep.L sites r Tree remoteRoster chooseCompanion FullRaw
variable (rareCopies:Finset Copy)(rareArgs:rareCopies→List (Link N.val))

def actualExplicitGlobalPriorGuardPacketJan02(k:Key):Packet:=by
  classical
  let P:=Recipe
  exact match actualOldComponentInheritedRole432 D SLog mult Bset Kset O k with
  | some (.inl e)=>
    let rare:=if h:e∈rareCopies then (rareArgs ⟨e,h⟩).toFinset else ∅
    actualExplicitMasterGuardReadPacketJan02 S V T v cut sites r
      (P.Ehard e∪P.Eint e∪rare)
      (ActualExplicitPriorGuardRecipeJan02.EGateRaw (fun e:E=>mult (.inl e)) P e ∪ FullRaw e)
  | some (.inr (.inr q))=>
    actualExplicitMasterGuardReadPacketJan02 S V T v cut sites r
      (P.Khard q) (ActualExplicitPriorGuardRecipeJan02.KGateRaw (fun e:E=>mult (.inl e)) P q)
  | _=>{}

theorem actualExplicitGlobalPriorGuardEZJan02(k:Key)(e:Copy)
    (hk:actualOldComponentInheritedRole432 D SLog mult Bset Kset O k=some (.inl e))
    (i:Act)(hi:(w0.loc i).1∈Recipe.Ehard e∪Recipe.Eint e):
    i∈(actualExplicitGlobalPriorGuardPacketJan02 D SLog mult S V T v cut sites r Kset O
      baseRecipe remoteRoster chooseCompanion FullRaw rareCopies rareArgs k).z:=by
  classical
  unfold actualExplicitGlobalPriorGuardPacketJan02
  rw [hk]
  apply actualExplicitMasterGuardZContainsJan02
  exact Finset.mem_union_left _ hi

theorem actualExplicitGlobalPriorGuardKZJan02(k:Key)(q:K)
    (hk:actualOldComponentInheritedRole432 D SLog mult Bset Kset O k=some (.inr (.inr q)))
    (i:Act)(hi:(w0.loc i).1∈Recipe.Khard q):
    i∈(actualExplicitGlobalPriorGuardPacketJan02 D SLog mult S V T v cut sites r Kset O
      baseRecipe remoteRoster chooseCompanion FullRaw rareCopies rareArgs k).z:=by
  classical
  unfold actualExplicitGlobalPriorGuardPacketJan02
  rw [hk]
  exact actualExplicitMasterGuardZContainsJan02 S V T v cut sites r _ _ i hi

theorem actualExplicitGlobalPriorGuardERawJan02(k:Key)(e:Copy)
    (hk:actualOldComponentInheritedRole432 D SLog mult Bset Kset O k=some (.inl e)):
    ActualExplicitPriorGuardRecipeJan02.EGateRaw (fun e:E=>mult (.inl e)) Recipe e⊆
      (actualExplicitGlobalPriorGuardPacketJan02 D SLog mult S V T v cut sites r Kset O
        baseRecipe remoteRoster chooseCompanion FullRaw rareCopies rareArgs k).raw:=by
  classical
  unfold actualExplicitGlobalPriorGuardPacketJan02
  rw [hk]
  exact Finset.subset_union_left.trans (actualExplicitMasterGuardRawContainsJan02 S V T v cut sites r _ _)

theorem actualExplicitGlobalPriorGuardKRawJan02(k:Key)(q:K)
    (hk:actualOldComponentInheritedRole432 D SLog mult Bset Kset O k=some (.inr (.inr q))):
    ActualExplicitPriorGuardRecipeJan02.KGateRaw (fun e:E=>mult (.inl e)) Recipe q⊆
      (actualExplicitGlobalPriorGuardPacketJan02 D SLog mult S V T v cut sites r Kset O
        baseRecipe remoteRoster chooseCompanion FullRaw rareCopies rareArgs k).raw:=by
  classical
  unfold actualExplicitGlobalPriorGuardPacketJan02
  rw [hk]
  exact actualExplicitMasterGuardRawContainsJan02 S V T v cut sites r _ _

theorem actualExplicitGlobalPriorRareZJan02(k:Key)(e:Copy)
    (hk:actualOldComponentInheritedRole432 D SLog mult Bset Kset O k=some (.inl e))
    (he:e∈rareCopies)(i:Act)(hi:(w0.loc i).1∈rareArgs ⟨e,he⟩):
    i∈(actualExplicitGlobalPriorGuardPacketJan02 D SLog mult S V T v cut sites r Kset O
      baseRecipe remoteRoster chooseCompanion FullRaw rareCopies rareArgs k).z:=by
  classical
  unfold actualExplicitGlobalPriorGuardPacketJan02
  rw [hk,dif_pos he]
  apply actualExplicitMasterGuardZContainsJan02
  exact Finset.mem_union_right _ (List.mem_toFinset.mpr hi)

/-- Each original global E retains every positive/negative
600r remoteness read at its own physical key. -/
def actualExplicitGlobalPriorRemoteSupportJan02 (KOriginal:K→Finset (Site N.val))(k:Key):Finset (NativeSite M.val):=
  match actualOldComponentInheritedRole432 D SLog mult Bset Kset O k with
  | some (.inl e)=>explicitWholeSiteCompleteRemoteSupportJan02 (fun e:E=>mult (.inl e)) C.gaugeStep.L r Tree remoteRoster FullRaw e
  | some (.inr (.inr q))=>(KOriginal q).image (nativeCenteredParent (m:=M.val) C.gaugeStep.L)
  | _=>∅

/-- Structural rare default read closure before graph. Only the
actual default variant has this true argument list. A numerical
profile/complement witness enters later on the physical Used. -/
def actualExplicitMasterRareDefaultPacketJan02(args:List (Link N.val)):Packet:=
  actualExplicitMasterGuardReadPacketJan02 S V T v cut sites r args.toFinset ∅

end Step17Source.Occupied.Marked
