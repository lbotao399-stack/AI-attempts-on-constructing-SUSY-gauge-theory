import ActualIntrinsicStaticLocalBankHeaderJan02
import ActualIntrinsicStaticLeafDecodeJan02

/-! One direct immutable per-key source payload of the
actual decoded local native header. The stored guard,
rare/default ordinal and complete prior mask query are
carried by the SAME decoded physical key. No additional
independent mapping or outside label. All requested keys
must have exactly one payload; absence/duplicate rejects.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open OriginalActualCompletePathMatrix948
noncomputable section
variable {G Chart RawSeed Own E K Ticket Basis Mark Payload:Type}
 [Fintype G][DecidableEq G][Fintype E][DecidableEq E][DecidableEq RawSeed]
 [DecidableEq Own][DecidableEq K][DecidableEq Ticket][DecidableEq Basis][DecidableEq Mark]
 [DecidableEq Payload]
variable (D SL:ActualHeldPathFamily Chart G G)
local notation "DP"=>D.shape
local notation "SP"=>SL.shape
local instance : Fintype (ActualPostGraphKey DP):=by
  letI:∀i j:G,Fintype (DP.Path i j):=DP.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SP):=by
  letI:∀i:G,Fintype (SP.Path i i):=fun i=>SP.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey DP):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SP):=Classical.decEq _
local notation "Exp"=>ActualStageExponentKey DP SP E
local notation "Code"=>Finset RawSeed⊕(K⊕(Option Ticket⊕(Exp×ℕ)))
variable (rows:List (Code×List (Option (Code×Finset Basis×Finset Mark))))
variable (actualOwners:Finset Own)(rawOwner:Own→Finset RawSeed)
local notation "mult"=>actualIntrinsicLocalMultiplicityJan02 D SL (rows.map Prod.fst)
local notation "BK"=>actualIntrinsicDecodedBsetJan02 D SL rows actualOwners rawOwner
local notation "KK"=>actualIntrinsicDecodedKsetJan02 D SL rows
local notation "OO"=>actualIntrinsicDecodedOsetJan02 D SL rows
local notation "Key"=>ActualSelectedGasKey (actualOccupiedSelectedBank mult BK KK OO)
local notation "encode"=>actualIntrinsicLocalGasEncodeJan02 mult BK KK OO rawOwner
variable (H:ActualIntrinsicStaticLocalHeaderJan02 D SL rows actualOwners rawOwner)
variable (payloads:List (Code×Payload))

/-- Every actual native key maps to its own literal one
payload, and the original payload order is exactly the
already decoded physical key order. No unused payload
records carry another independent trace representation. -/
structure ActualIntrinsicCanonicalPayloadReceiptJan02 where
  at:Key→Payload
  exact: H.keys.map (fun k=>(encode k,at k))=payloads

def actualIntrinsicCanonicalPayloadBuildJan02:
    Option (ActualIntrinsicCanonicalPayloadReceiptJan02 D SL rows actualOwners rawOwner H payloads):=by
  classical
  if h:∀k:Key,∃p:Payload,(encode k,p)∈payloads then
    let at:Key→Payload:=fun k=>Classical.choose (h k)
    if he:H.keys.map (fun k=>(encode k,at k))=payloads then some ⟨at,he⟩ else none
  else none

/-- If the actual physical key codes are injective and the
literal payload rows have unique physical keys, the
payload value is uniquely fixed by the actual static leaf.
No numerical-value sorting or choosing a favorable guard. -/
theorem actualIntrinsicCanonicalPayloadUniqueJan02
    (hN:(payloads.map Prod.fst).Nodup)
    (a b:ActualIntrinsicCanonicalPayloadReceiptJan02 D SL rows actualOwners rawOwner H payloads):
    a.at=b.at:=by
  classical
  funext k
  have hk:k∈H.keys:=actualIntrinsicStaticLocalHeaderAllJan02 D SL rows actualOwners rawOwner H k
  have ha:(encode k,a.at k)∈payloads:=by
    rw [←a.exact]
    exact List.mem_map.mpr ⟨k,hk,rfl⟩
  have hb:(encode k,b.at k)∈payloads:=by
    rw [←b.exact]
    exact List.mem_map.mpr ⟨k,hk,rfl⟩
  obtain ⟨i,hi,hai⟩:=List.mem_iff_getElem.mp ha
  obtain ⟨j,hj,hbj⟩:=List.mem_iff_getElem.mp hb
  have hi':i<(payloads.map Prod.fst).length:=by simpa
  have hj':j<(payloads.map Prod.fst).length:=by simpa
  have hkey:(payloads.map Prod.fst)[i]'hi'=(payloads.map Prod.fst)[j]'hj':=by
    simp only [List.getElem_map,hai,hbj]
  have hij: i=j:=(hN.getElem_inj_iff (hi:=hi') (hj:=hj')).mp hkey
  subst j
  exact congrArg Prod.snd (hai.symm.trans hbj)

end
end Step17Source.Occupied.Marked
