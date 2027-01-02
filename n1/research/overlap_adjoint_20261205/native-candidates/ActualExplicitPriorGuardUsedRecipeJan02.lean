import ActualOldOccupiedPhysicalGuardedPrior432
import B7ActualOldWholeSiteCompleteGuardFullRaw432
import ActualOldCurrentUsedColorSaturation432

/-! Break pregraph/post-Used circularity of original numerical prior
guard record. Structural recipe retains actual E/K read geometry and
original remote/variant; only after the exact selected component read
union is formed are the Used membership proof fields inserted.
Source candidate, strict native replay pending. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
variable {N M : ℕ+}{I RR E K Optional Mark : Type}
  [Fintype I][DecidableEq I][Fintype RR][DecidableEq E][DecidableEq K]
  [Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
variable (mult:E→ℕ)
local notation "Copy"=>Σe:E,Fin(mult e)

/-- Exact data fields of the actual old guard before EhardUsed,
EintUsed and KhardUsed were required. Preserve all original
support/flag/remote/variant data; no arbitrary replacement value. -/
structure ActualExplicitPriorGuardRecipeJan02 where
  ESupport:Copy→Finset (Site N.val)
  Ehard:Copy→Finset (Link N.val)
  Eint:Copy→Finset (Link N.val)
  remote:Copy→Bool
  variant:Copy→ActualOldOccupiedEVariant432
  valid:∀c,actualOldOccupiedEVariantValid432 (remote c) (variant c)
  KSupport:K→Finset (Site N.val)
  KFlags:K→Finset (Site N.val)
  KFlagsSub:∀k,KFlags k⊆KSupport k
  Khard:K→Finset (Link N.val)

variable (R : ActualExplicitPriorGuardRecipeJan02 (N:=N) (K:=K) mult)

def ActualExplicitPriorGuardRecipeJan02.EGateRaw (c:Copy) : Finset (Link N.val) :=
  actualOldOccupiedIncomingGoodReads432 (R.ESupport c) ∪ R.Ehard c

def ActualExplicitPriorGuardRecipeJan02.KGateRaw (k:K) : Finset (Link N.val) :=
  actualOldOccupiedIncomingGoodReads432 (R.KSupport k\R.KFlags k) ∪
    actualOldOccupiedIncomingGoodReads432 (R.KFlags k) ∪ R.Khard k

variable {Seed:Type}[Fintype Seed]
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (L:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
variable (remoteRoster:ActualOldWholeSiteRemoteRead432 (N:=N)(M:=M) mult)
variable (chooseCompanion:Copy→Bool)

/-- Literal original complete U argument list for each actual numbered
E tensor occurrence (all positive/negative indicator reads and every true
U argument). Distinct coordinate resolutions of a fixed geometric source
share this list. It is NOT all arbitrary auxiliary graph dependencies. -/
variable (FullRaw:Copy→Finset (Link N.val))

def explicitWholeSiteFullRemoteRosterJan02 :
    ActualOldWholeSiteRemoteRead432 (N:=N) (M:=M) mult :=
  {remoteRoster with nonTree:=actualOldWholeSiteActualNonTreeInputs432 tree FullRaw}

/-- Exact later complete remoteness donor, not the older necessary-only
600r predicate. Every fine link incident to the 600r core is tested;
its nested 10r seed queries enter graph support separately. Hard/internal
uses the same complete genuine U input list even on the raw branch. -/
def explicitWholeSiteRecipeJan02 :
    ActualExplicitPriorGuardRecipeJan02 (N:=N) (K:=K) mult :=
  let R0:=explicitWholeSiteFullRemoteRosterJan02 mult tree remoteRoster FullRaw
  {R with
    Ehard:=actualOldWholeSiteActualRegularInputs432 L sites r tree FullRaw,
    Eint:=actualOldWholeSiteActualRegularInputs432 L sites r tree FullRaw,
    remote:=actualOldWholeSiteCompleteRemote432 L sites r tree R0,
    variant:=fun c=>if actualOldWholeSiteCompleteRemote432 L sites r tree R0 c then
      if chooseCompanion c then .companion else .principal else .raw,
    valid:=by intro c;cases h:actualOldWholeSiteCompleteRemote432 L sites r tree R0 c <;>
      simp [h,actualOldOccupiedEVariantValid432] <;> split <;> simp [actualOldOccupiedEVariantValid432,h]}

/-- Physical branch identity uses either the actual principal/companion
choice if remote, or the sole raw term. A finite Boolean encoding must
not count both bits on the raw branch. -/
def explicitWholeSiteChoiceAllowedJan02(c:Copy):Prop:=
  (explicitWholeSiteRecipeJan02 mult R L sites r tree remoteRoster chooseCompanion FullRaw).remote c=true
    ∨ chooseCompanion c=false

theorem explicitWholeSiteFailedChoiceUniqueJan02(c:Copy)
    (h:(explicitWholeSiteRecipeJan02 mult R L sites r tree remoteRoster chooseCompanion FullRaw).remote c=false)
    (ha:explicitWholeSiteChoiceAllowedJan02 mult R L sites r tree remoteRoster chooseCompanion FullRaw c):
    chooseCompanion c=false:=by
  rcases ha with ha|ha
  · rw [h] at ha; contradiction
  · exact ha

def explicitWholeSiteCompleteRemoteSupportJan02(c:Copy):Finset (NativeSite M.val):=
  actualOldWholeSiteCompleteRemoteQuery432 L r
    (explicitWholeSiteFullRemoteRosterJan02 mult tree remoteRoster FullRaw) c

theorem explicitWholeSiteFailedActualSeedJan02(c:Copy)
    (h:(explicitWholeSiteRecipeJan02 mult R L sites r tree remoteRoster chooseCompanion FullRaw).remote c=false):
    ∃s:Seed,∃y∈sites s,y∈explicitWholeSiteCompleteRemoteSupportJan02 mult L r tree remoteRoster FullRaw c:=
  actualOldWholeSiteCompleteRemoteFailed432 L sites r tree
    (explicitWholeSiteFullRemoteRosterJan02 mult tree remoteRoster FullRaw) c h

variable (selectedE:Finset Copy)(selectedK:Finset K)

/-- Only local numeric hard/int guard slots outside this actual
selected component become empty in its private numerical copy
of the PG record. The global physical support/flag/role/remote
registry is NEVER overwritten; its real baseline is still used
for other components. On selected roles every field is literal
the original recipe. The compiler must only evaluate these actual
selected roles, as in the original ordered Roles list. -/
def actualLocalNumericRecipeJan02 :
    ActualExplicitPriorGuardRecipeJan02 (N:=N) (K:=K) mult :=
  {R with
    Ehard:=fun c=>if c∈selectedE then R.Ehard c else ∅,
    Eint:=fun c=>if c∈selectedE then R.Eint c else ∅,
    remote:=fun c=>if c∈selectedE then R.remote c else false,
    variant:=fun c=>if c∈selectedE then R.variant c else .raw,
    valid:=by intro c; by_cases h:c∈selectedE
      · simp only [h,if_pos]; exact R.valid c
      · simp [h,actualOldOccupiedEVariantValid432],
    Khard:=fun k=>if k∈selectedK then R.Khard k else ∅}

theorem actualLocalEhard_eq (c:Copy)(h:c∈selectedE):
    (actualLocalNumericRecipeJan02 mult R selectedE selectedK).Ehard c=R.Ehard c:=by
  simp [actualLocalNumericRecipeJan02,h]
theorem actualLocalEint_eq (c:Copy)(h:c∈selectedE):
    (actualLocalNumericRecipeJan02 mult R selectedE selectedK).Eint c=R.Eint c:=by
  simp [actualLocalNumericRecipeJan02,h]
theorem actualLocalKhard_eq (k:K)(h:k∈selectedK):
    (actualLocalNumericRecipeJan02 mult R selectedE selectedK).Khard k=R.Khard k:=by
  simp [actualLocalNumericRecipeJan02,h]

theorem actualLocalRemote_eq (c:Copy)(h:c∈selectedE):
    (actualLocalNumericRecipeJan02 mult R selectedE selectedK).remote c=R.remote c:=by
  simp [actualLocalNumericRecipeJan02,h]
theorem actualLocalVariant_eq (c:Copy)(h:c∈selectedE):
    (actualLocalNumericRecipeJan02 mult R selectedE selectedK).variant c=R.variant c:=by
  simp [actualLocalNumericRecipeJan02,h]

/-- Every actual hard and internal/rare Gaussian radius is a
whole physical link/color query. Pregraph role support and
other original per-label reads are still separate. -/
def actualSelectedGuardLinksJan02 : Finset (Link N.val) :=
  (selectedE.biUnion (fun c=>R.Ehard c∪R.Eint c)) ∪
    (selectedK.biUnion R.Khard)

def actualSelectedGuardRawJan02 : Finset (Link N.val) :=
  (selectedE.biUnion (ActualExplicitPriorGuardRecipeJan02.EGateRaw mult R)) ∪
    (selectedK.biUnion (ActualExplicitPriorGuardRecipeJan02.KGateRaw mult R))

variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (hUsed:∀i:I,(A.w.loc i).1∈actualSelectedGuardLinksJan02 mult R selectedE selectedK→i∈A.used)

/-- Discharge the exact original proof-bearing Used record AFTER
the complete physical selection is built. Active links come from
the full three-color coordinate roster, not numerical nonzero. -/
def certifySelectedPriorGuardJan02 :
    ActualOldOccupiedPriorGuardGeometry432 A mult (K:=K) where
  ESupport:=R.ESupport
  Ehard:=(actualLocalNumericRecipeJan02 mult R selectedE selectedK).Ehard
  Eint:=(actualLocalNumericRecipeJan02 mult R selectedE selectedK).Eint
  remote:=(actualLocalNumericRecipeJan02 mult R selectedE selectedK).remote
  variant:=(actualLocalNumericRecipeJan02 mult R selectedE selectedK).variant
  valid:=(actualLocalNumericRecipeJan02 mult R selectedE selectedK).valid
  KSupport:=R.KSupport
  KFlags:=R.KFlags
  KFlagsSub:=R.KFlagsSub
  Khard:=(actualLocalNumericRecipeJan02 mult R selectedE selectedK).Khard
  EhardUsed c e he i hloc:=by
    by_cases hc:c∈selectedE
    · apply hUsed
      rw [hloc]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
        ⟨c,hc,Finset.mem_union.mpr (Or.inl (by simpa [actualLocalNumericRecipeJan02,hc] using he))⟩))
    · simp [actualLocalNumericRecipeJan02,hc] at he
  EintUsed c e he i hloc:=by
    by_cases hc:c∈selectedE
    · apply hUsed
      rw [hloc]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
        ⟨c,hc,Finset.mem_union.mpr (Or.inr (by simpa [actualLocalNumericRecipeJan02,hc] using he))⟩))
    · simp [actualLocalNumericRecipeJan02,hc] at he
  KhardUsed k e he i hloc:=by
    by_cases hk:k∈selectedK
    · apply hUsed
      rw [hloc]
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨k,hk,by simpa [actualLocalNumericRecipeJan02,hk] using he⟩))
    · simp [actualLocalNumericRecipeJan02,hk] at he

end Step17Source.Occupied.Marked
end
