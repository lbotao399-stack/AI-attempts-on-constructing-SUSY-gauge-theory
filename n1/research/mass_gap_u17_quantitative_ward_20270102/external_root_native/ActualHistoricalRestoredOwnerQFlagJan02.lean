import ActualHistoricalRestoredQFlagJan02
import ActualOldRestoredCorrectionSupportFlagsQuotient432

/-! Literal q-local restored OWNER flags. Do not take the
union of flags of unrelated restored connected components in
one whole original packing. Exact same original selected flag
type, omitted correction multiplicity and restoredOwner. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFlaggedCorrectionOwner851 XuGap.ActualExteriorCoefficientRead851
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOutputBadMagnitudeCoverage851
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{n:ℕ}[NeZero n]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {F B C K0:Type}[Fintype F][Fintype B][Fintype C][Fintype K0]
  [DecidableEq F][DecidableEq B][DecidableEq C]
variable (R:Input (n:=n)(m:=N.val)(F:=F)(B:=B)(C:=C)(K:=K0))
variable {Label Mark:Type}[Fintype Label][DecidableEq Label]
  [Fintype Mark][LinearOrder Mark]
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Out" => SignedSlot (Slot N.val)
local notation "Basis" => Finset Out
local notation "Activity" => ActualIntegratedFullActivity
  (Site:=NativeSite N.val)(ExtLabel:=Mark)(Out:=Out)
local notation "Bank" => ExternalBank (ExtLabel:=Mark)(Out:=Out)
variable (Γ0:Label→Activity)
local notation "Γ" => actualHistoricalGuardedActivitiesJan02 R Γ0
variable (L:Finset Label) {H:ℕ}
local notation "Flag" => ActualSelectedFlaggedFull Γ L
local notation "Reg" => actualFullOmittedRegular Γ L (H:=H)
local notation "Bf" => fun (f:Flag)=>(Γ f.1).X
local notation "Jf" => fun (f:Flag)=>(Γ f.1).D
local notation "Cr" => fun (a:Reg)=>actualFullRegularRootedSupport Γ a.val
variable (mult:Reg→ℕ)
local notation "Occ" => Occurrence Bf Cr mult

/-- One original connected restored owner, with all exact flagged
occurrences and only its own genuine selected flag factors. -/
def actualHistoricalOwnerFlagRosterJan02(a:Occ):Finset Flag:=by
  classical
  exact Finset.univ.filter (fun f:Flag=>
    restoredOwner Bf Cr mult (.inl f)=restoredOwner Bf Cr mult a)

def actualHistoricalOwnerFlagsJan02(a:Occ):Finset (NativeSite N.val):=
  (actualHistoricalOwnerFlagRosterJan02 R Γ0 L mult a).biUnion Jf

theorem actualHistoricalOwnerFlags_eqAssignedJan02(a:Occ)(x:NativeSite N.val):
    x∈actualHistoricalOwnerFlagsJan02 R Γ0 L mult a↔
      x∈assignedRestoredFlags Bf Cr mult Jf (restoredOwner Bf Cr mult a):=by
  classical
  constructor
  · intro hx
    obtain ⟨f,hf,hJ⟩:=Finset.mem_biUnion.mp hx
    exact ⟨f,(Finset.mem_filter.mp hf).2,hJ⟩
  · rintro ⟨f,hf,hJ⟩
    exact Finset.mem_biUnion.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩,hJ⟩

/-- A genuine q owner's original flagged factor list. The
correction copies and original owner-specific factorial are
retained separately exactly as emitted. A zero flagged factor
kills the product even if correction factors have arbitrary
sign or mark content. -/
def actualHistoricalOwnerFlagBanksJan02(a:Occ):List Bank:=by
  classical
  exact (actualHistoricalOwnerFlagRosterJan02 R Γ0 L mult a).toList.map
    (fun f=>(Γ f.1).bank)

theorem actualHistoricalOwnerFlagBanksMissingZeroJan02(a:Occ)
    (odd:Mark→Bool)(corrections:List Bank)
    (d:NativeSite N.val)
    (hd:d∈assignedRestoredFlags Bf Cr mult Jf (restoredOwner Bf Cr mult a))
    (hbad:d∉actualOutputBadSites R):
    actualFullBankOrderedProd odd
      (actualHistoricalOwnerFlagBanksJan02 R Γ0 L mult a++corrections)=(fun _=>0):=by
  classical
  have hD: d∈actualHistoricalOwnerFlagsJan02 R Γ0 L mult a:=
    (actualHistoricalOwnerFlags_eqAssignedJan02 R Γ0 L mult a d).2 hd
  obtain ⟨f,hf,hfd⟩:=Finset.mem_biUnion.mp hD
  have hfail:actualOutputBadSites R∩(Γ f.1).X≠(Γ f.1).D:=by
    intro he
    exact hbad (Finset.mem_inter.mp (he.symm ▸ hfd)).1
  have hv:=actualHistoricalRestoredFlagValueZeroJan02 R Γ0 f.1 hfail
  have hz:(Γ f.1).bank=(fun _=>0):=by
    funext I
    simp [ActualIntegratedFullActivity.bank,hv]
  apply actualFullBankOrderedProdZeroJan02
  apply List.mem_append.mpr
  left
  unfold actualHistoricalOwnerFlagBanksJan02
  exact List.mem_map.mpr ⟨f,Finset.mem_toList.mpr hf,hz⟩

variable {Q E K PriorRead:Type}[DecidableEq E][DecidableEq K]
variable (P:ActualOldEmittedPhysicalRoleSource432 (N:=N)
  (Q:=Q)(E:=E)(K:=K)(Mark:=Mark)(Read:=PriorRead))

/-- One actual original connected restored q emitted to a K key,
using that connected owner's exact flags. hRaw is the true
owner-local emitter equation with original correction copies and
factorial; no global full-packing or other-owner factors enter it. -/
theorem actualHistoricalRestoredOwnerQMissingFlagZeroJan02
    (q:Q)(a:Occ)(odd:Mark→Bool)(corrections:List Bank)
    (I:Finset Mark)(A:Basis)(pref:ℂ)
    (hRaw:P.raw q I A=pref*actualOutputCoefficient A
      (actualFullBankOrderedProd odd
        (actualHistoricalOwnerFlagBanksJan02 R Γ0 L mult a++corrections) I))
    (d:NativeSite N.val)
    (hd:d∈assignedRestoredFlags Bf Cr mult Jf (restoredOwner Bf Cr mult a))
    (hbad:d∉actualOutputBadSites R):
    P.raw q I A=0:=by
  rw [hRaw,actualHistoricalOwnerFlagBanksMissingZeroJan02 R Γ0 L mult a odd corrections d hd hbad]
  simp

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualHistoricalOwnerFlags_eqAssignedJan02
#print axioms Step17Source.Occupied.Marked.actualHistoricalRestoredOwnerQMissingFlagZeroJan02
