import ActualIntrinsicCanonicalPriorGeometrySourceJan02
import ActualIntrinsicPhysicalRareDecodeJan02
import ActualIntrinsicLocalPriorPacketJan02

/-! Direct selection of the original actual per-copy E
companion branch and bounded rare ordinal from one
immutable local trace. Recompute the actual complete remote
test and original raw/hard/orbit lists; no arbitrary Boolean
or globally admitted branch. Check the entire stored guard
code against the original computed variant. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualGeneratedSeedGeometry851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{E K Optional Owner Seed:Type}
 [Fintype E][DecidableEq E][DecidableEq K][DecidableEq Optional][DecidableEq Owner][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "NS"=>Slot M.val
variable [LinearOrder NS][DecidableEq NS]
variable (D SL:PathMatrix NS NS)
local instance : Fintype (ActualPostGraphKey D):=by
  letI:∀i j:NS,Fintype (D.Path i j):=D.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SL):=by
  letI:∀i:NS,Fintype (SL.Path i i):=fun i=>SL.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SL):=Classical.decEq _
variable (mult:ActualStageExponentKey D SL E→ℕ)
variable (Bset:Finset Owner)(Kset:Finset K)(O:Finset Optional)
local notation "Key"=>ActualSelectedGasKey (actualOccupiedSelectedBank mult Bset Kset O)
local notation "Copy"=>Σe:E,Fin(mult (.inl e))
local notation "Ekey" e=>actualIncomingCopyKey mult Bset Kset O (.inl e.1) e.2
local notation "Guard"=>ActualExplicitLocalGuardTraceJan02 (Site N.val) (Link N.val)
local notation "Role"=>ActualOldComponentInheritedRole432 D SL mult Bset Kset O

variable (L:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
variable (baseRecipe:ActualExplicitPriorGuardRecipeJan02 (N:=N)(K:=K) (fun e:E=>mult (.inl e)))
variable (remoteRoster:ActualOldWholeSiteRemoteRead432 (N:=N)(M:=M) (fun e:E=>mult (.inl e)))
variable (raw orbit:Copy→Finset (Link N.val))
local notation "R0"=>explicitWholeSiteFullRemoteRosterJan02 (fun e:E=>mult (.inl e)) tree remoteRoster raw
local notation "remote" e=>actualOldWholeSiteCompleteRemote432 L sites r tree R0 e
local notation "args" e=>((raw e).filter (fun a=>actualActiveLink sites L r tree a=true)).toList

/-- Finite original one-copy E decision. The real original
selector has exactly one raw branch if remote fails and
one principal plus genuine ordered companion choices if
remote succeeds. Never accept a second raw Boolean. -/
def actualIntrinsicCanonicalEAlternativeFromCodeJan02(e:Copy)(c:Option (Bool×Option ℕ)):
    Option (ActualExplicitEAlternativeJan02 (remote e) (args e).length):=by
  classical
  exact match c with
  | none=>none
  | some c=>
    if h:∀i,c.2=some i→remote e=true∧i<(args e).length then
      let z:=actualExplicitEAlternativeFromOrdinalJan02 (remote e) (args e).length c.2 h
      if actualExplicitEAlternativeCompanionJan02 (remote e) (args e).length z=c.1 then some z else none
    else none

-- Stored fields are deterministic payloads decoded from the
-- same immutable static key, never another selected source.
variable (storedGuard:Key→Guard)(storedVariant:Key→Option (Bool×Option ℕ))
local notation "getAlt" e=>actualIntrinsicCanonicalEAlternativeFromCodeJan02 D SL mult
  L sites r tree remoteRoster raw e (storedVariant (Ekey e))
local notation "Alt" e=>ActualExplicitEAlternativeJan02 (remote e) (args e).length
variable (choices:∀e:Copy,Alt e)
local notation "companion" e=>actualExplicitEAlternativeCompanionJan02
  (remote e) (args e).length (choices e)
local notation "Whole"=>explicitWholeSiteRecipeJan02 (fun e:E=>mult (.inl e)) baseRecipe
  L sites r tree remoteRoster companion raw

/-- Exact current recomputed guard with the two actual
different complete lists (numerical FullRaw and orbit
structural), original previous K flags and physical active
rows. The stored code is checked, never used as a shortcut
for the numerical operator. -/
def actualIntrinsicCanonicalPriorGuardRecomputedJan02(k:Key):Guard:=
  match Role k with
  | some (.inl e)=>.E (Whole.ESupport e) (Whole.Ehard e) (Whole.Eint e)
      (Whole.remote e) (Whole.variant e) (raw e) (orbit e)
      (actualOldWholeSiteActualRegularInputs432 L sites r tree orbit e) (args e)
  | some (.inr (.inr q))=>.K (Whole.KSupport q) (Whole.KFlags q) (Whole.Khard q)
  | _=>.none

structure ActualIntrinsicCanonicalPriorGuardSelectionJan02 where
  choices:∀e:Copy,Alt e
  variantExact:∀e:Copy,getAlt e=some (choices e)
  guardExact:∀k,actualIntrinsicCanonicalPriorGuardRecomputedJan02 D SL mult Bset Kset O L sites r tree
    baseRecipe remoteRoster raw orbit choices k=storedGuard k
  noExtraVariant:∀k,(∀e:Copy,k≠Ekey e)→storedVariant k=none

/-- All finite actual E roles must decode, then verify the
full actual physical guard for every local key. The only
possible extra trace field outside an E role is absent;
the original optional default branch has its own actual
separately decoded bounded ordinal. -/
def actualIntrinsicCanonicalPriorGuardSelectionBuildJan02:
    Option (ActualIntrinsicCanonicalPriorGuardSelectionJan02 D SL mult Bset Kset O L sites r tree
      baseRecipe remoteRoster raw orbit storedGuard storedVariant):=by
  classical
  if h:∀e:Copy,∃z:Alt e,getAlt e=some z then
    let cho:∀e:Copy,Alt e:=fun e=>Classical.choose (h e)
    have hc:∀e,getAlt e=some (cho e):=fun e=>Classical.choose_spec (h e)
    if hg:(∀k,actualIntrinsicCanonicalPriorGuardRecomputedJan02 D SL mult Bset Kset O L sites r tree
        baseRecipe remoteRoster raw orbit cho k=storedGuard k)∧
        (∀k,(∀e:Copy,k≠Ekey e)→storedVariant k=none) then
      some ⟨cho,hc,hg.1,hg.2⟩
    else none
  else none

end
end Step17Source.Occupied.Marked
