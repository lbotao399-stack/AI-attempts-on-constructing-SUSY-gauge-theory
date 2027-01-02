import ActualOccupiedIncomingRegularCopies432
import ActualIntrinsicOwnerChartJan02

/-! Local actual original selected gas bank on requested
true original raw owner components and actual local K/O
and numbered exponent copies. Geometry still uses all
actual canonical selected seed sites, including Bad outside;
only the local numerical role roster restricts Bset.
No assertion of a globally admitted selected configuration. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
noncomputable section
variable {Owner RawSeed E K Ticket:Type}
 [Fintype E][DecidableEq E][DecidableEq Owner][DecidableEq RawSeed][DecidableEq K][DecidableEq Ticket]
variable (mult:E→ℕ)(Bset:Finset Owner)(Kset:Finset K)(O:Finset Ticket)
variable (rawOwner:Owner→Finset RawSeed)
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
local notation "Native"=>ActualSelectedGasKey Bank
local notation "Intrinsic"=>Finset RawSeed⊕(K⊕(Option Ticket⊕(E×ℕ)))

/-- Original selected native key to literal intrinsic physical
label; no outside native quotient component ordinal survives. -/
def actualIntrinsicLocalGasEncodeJan02(k:Native):Intrinsic:=
  match k.val with
  | .inl b=>.inl (rawOwner b)
  | .inr (.inl k)=>.inr (.inl k)
  | .inr (.inr (.inl p))=>.inr (.inr (.inl (some p)))
  | .inr (.inr (.inr ⟨e,i⟩))=>.inr (.inr (.inr (e,i.val)))

/-- Exact finite local inverse. Failure is malformed source
presence, not a local zero coefficient or global outside
admission check. Actual owner raw sets have injective image. -/
def actualIntrinsicLocalGasDecodeJan02(k:Intrinsic):Option Native:=by
  classical
  exact match k with
  | .inl c=>do
    let o←Bset.toList.find? (fun x=>rawOwner x=c)
    if h:o∈Bset then some ⟨.inl o,by
      simp [actualGasSelectedBank,actualOccupiedSelectedBank,h]⟩ else none
  | .inr (.inl k)=>if h:k∈Kset then some ⟨.inr (.inl k),by
      simp [actualGasSelectedBank,actualOccupiedSelectedBank,h]⟩ else none
  | .inr (.inr (.inl none))=>none
  | .inr (.inr (.inl (some p)))=>if h:p∈O then some ⟨.inr (.inr (.inl p)),by
      simp [actualGasSelectedBank,actualOccupiedSelectedBank,h]⟩ else none
  | .inr (.inr (.inr (e,i)))=>if h:i<mult e then
      some (actualIncomingCopyKey mult Bset Kset O e ⟨i,h⟩) else none

/-- Original local key order computed from immutable static
rank, and checked to enumerate precisely the local original
numbered bank (including zero values and empty first slots). -/
def actualIntrinsicLocalGasOrderJan02(ks:List Intrinsic):Option (List Native):=by
  classical
  exact do
    let l←ks.mapM (actualIntrinsicLocalGasDecodeJan02 mult Bset Kset O rawOwner)
    if l.Nodup ∧ l.toFinset=Finset.univ then some l else none

end
end Step17Source.Occupied.Marked
