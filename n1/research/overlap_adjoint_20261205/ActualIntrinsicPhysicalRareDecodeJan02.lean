import ActualIntrinsicLocalRarePrefixJan02
import ActualExplicitOwnerSelectionTraceJan02
import ActualCorrectedDefaultRareArgsJan02
import ActualExplicitGaugeMasterReadsJan02

/-! Direct physical rare record decoding from the actual
intrinsic guard and original optional default source.
Retain genuine original selected branch and bounded
ordered representative, never invent an identity on malformed
selected companion/default. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N M:ℕ+}{F B C K:Type}
 [Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq B][DecidableEq C]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "Pr"=>ActualOldOwnerProfileKey432 F B N.val
local notation "Prefix"=>Σargs:List (Link N.val),Fin args.length
variable (active:Link N.val→Bool)
variable (hardRaw:Pr→Finset (Link N.val))

/-- The same literal original physical default argument list.
Original deterministic order of the finite physical roster
is fixed and shared before choosing one representative. -/
def actualIntrinsicDefaultRareArgsJan02(p:Pr):List (Link N.val):=
  (actualCorrectedDefaultRareArgsJan02 (m:=M.val) active hardRaw p).toList

def actualIntrinsicRarePrefixAtOrdinalJan02(args:List (Link N.val))(i:ℕ):Option Prefix:=
  if h:i<args.length then some ⟨args,⟨i,h⟩⟩ else none

/-- E companion must use its actual stored arguments and
representative, default its actual physical argument roster.
The Option outer layer distinguishes absent required
physical source from genuine unit rare branch. -/
def actualIntrinsicPhysicalRareDecodeJan02
    (guard:ActualExplicitLocalGuardTraceJan02 (Site N.val) (Link N.val))
    (variant:Option (Bool×Option ℕ))(default:Option Pr)(rep:Option ℕ):Option (Option Prefix):=
  match guard,variant,default,rep with
  | .E _ _ _ true .companion _ _ _ args,some (true,some i),none,none=>
      (actualIntrinsicRarePrefixAtOrdinalJan02 args i).map some
  | .E _ _ _ true .principal _ _ _ _,some (true,none),none,none=>some none
  | .E _ _ _ false .raw _ _ _ _,some (false,none),none,none=>some none
  | .none,none,some p,some i=>
      (actualIntrinsicRarePrefixAtOrdinalJan02 (actualIntrinsicDefaultRareArgsJan02 active hardRaw p) i).map some
  | .none,none,none,none=>some none
  | .K _ _ _,none,none,none=>some none
  | _,_,_,_=>none

/-- Global OwnerTrace's Bool is remoteComplete, NOT the
companion bit. A genuine remote principal must be accepted
with true/none; the incompatible old false/none code rejected. -/
theorem actualIntrinsicRemotePrincipalRareDecodeJan02
    (support:Finset (Site N.val))(hard int raw orbitRaw orbitInt:Finset (Link N.val))
    (args:List (Link N.val)):
    actualIntrinsicPhysicalRareDecodeJan02 active hardRaw
      (.E support hard int true .principal raw orbitRaw orbitInt args) (some (true,none)) none none=some none:=rfl

theorem actualIntrinsicRemotePrincipalFalseCodeRejectedJan02
    (support:Finset (Site N.val))(hard int raw orbitRaw orbitInt:Finset (Link N.val))
    (args:List (Link N.val)):
    actualIntrinsicPhysicalRareDecodeJan02 active hardRaw
      (.E support hard int true .principal raw orbitRaw orbitInt args) (some (false,none)) none none=none:=rfl

theorem actualIntrinsicRawRareDecodeJan02
    (support:Finset (Site N.val))(hard int raw orbitRaw orbitInt:Finset (Link N.val))
    (args:List (Link N.val)):
    actualIntrinsicPhysicalRareDecodeJan02 active hardRaw
      (.E support hard int false .raw raw orbitRaw orbitInt args) (some (false,none)) none none=some none:=rfl

theorem actualIntrinsicCompanionRareDecodeJan02
    (support:Finset (Site N.val))(hard int raw orbitRaw orbitInt:Finset (Link N.val))
    (args:List (Link N.val))(i:Fin args.length):
    actualIntrinsicPhysicalRareDecodeJan02 active hardRaw
      (.E support hard int true .companion raw orbitRaw orbitInt args) (some (true,some i.val)) none none=
        some (some ⟨args,i⟩):=by
  simp [actualIntrinsicPhysicalRareDecodeJan02,actualIntrinsicRarePrefixAtOrdinalJan02,i.isLt]

end
end Step17Source.Occupied.Marked
