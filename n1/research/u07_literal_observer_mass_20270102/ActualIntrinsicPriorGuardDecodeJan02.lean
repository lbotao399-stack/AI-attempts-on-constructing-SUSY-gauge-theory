import ActualIntrinsicLocalGuardedPriorJan02
import ActualExplicitOwnerSelectionTraceJan02

/-! Direct local old E/K guard receiver. Immutable actual
numbered exponent copy and actual historical K key select
their literal original per-key stored guard record, not
a global representative or newly chosen support. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N:ℕ+}{I RR E K:Type}
 [Fintype I][DecidableEq I][Fintype RR][DecidableEq E][DecidableEq K]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)(mult:E→ℕ)(Klocal:Finset K)
local notation "Copy"=>Σe:E,Fin(mult e)
local notation "Guard"=>ActualExplicitLocalGuardTraceJan02 (Site N.val) (Link N.val)
local notation "Used"=>A.used

structure ActualIntrinsicEGuardRecordJan02 where
  support:Finset (Site N.val)
  hard int:Finset (Link N.val)
  remote:Bool
  variant:ActualOldOccupiedEVariant432
  raw orbitRaw orbitInt:Finset (Link N.val)
  rareArgs:List (Link N.val)
structure ActualIntrinsicKGuardRecordJan02 where
  support flags:Finset (Site N.val)
  hard:Finset (Link N.val)

def actualIntrinsicParseEGuardJan02:Guard→Option (ActualIntrinsicEGuardRecordJan02 (N:=N))
  | .E s h t b v r o oi a=>some ⟨s,h,t,b,v,r,o,oi,a⟩
  | _=>none

def actualIntrinsicParseKGuardJan02:Guard→Option (ActualIntrinsicKGuardRecordJan02 (N:=N))
  | .K s d h=>some ⟨s,d,h⟩
  | _=>none

-- The actual intrinsic local selected list already carries exact
-- numbered role labels and its original guard record. Use actual
-- E(copy) and K(k), no outside tag. Optional old role is scalar 1.
/-- The exact stored guard record is recovered by the
literal unique physical key. No numeric predicate or
globally admitted representative affects this find. -/
theorem actualIntrinsicGuardFindUniqueJan02{K V:Type}[DecidableEq K]
    (rows:List (K×V))(p:K×V)(hu:(rows.map Prod.fst).Nodup)(hp:p∈rows):
    rows.find? (fun r=>r.1=p.1)=some p:=by
  induction rows with
  | nil=>simp at hp
  | cons a rows ih=>
    simp only [List.map_cons,List.nodup_cons] at hu
    rcases List.mem_cons.mp hp with rfl|hp
    · simp
    · have hn:a.1≠p.1:=by
        intro h
        apply hu.1
        rw [h]; exact List.mem_map.mpr ⟨p,hp,rfl⟩
      simp [hn,ih hu.2 hp]

variable (Erows:List ((E×ℕ)×Guard))(Krows:List (K×Guard))

def actualIntrinsicLookupEGuardJan02(c:Copy):Option (ActualIntrinsicEGuardRecordJan02 (N:=N)):=do
  let row←(Erows.find? (fun t=>t.1=(c.1,c.2.val)))
  actualIntrinsicParseEGuardJan02 row.2

def actualIntrinsicLookupKGuardJan02(k:↥Klocal):Option (ActualIntrinsicKGuardRecordJan02 (N:=N)):=do
  let row←(Krows.find? (fun t=>t.1=k.val))
  actualIntrinsicParseKGuardJan02 row.2

/-- Exact local records and complete literal source checks.
The old guard receiver needs no arbitrary full input callback.
Membership/source checks are generated from the true local
intrinsic first-read and declared previous emission geometry.
No unselected K demands numerical data. -/
structure ActualIntrinsicGuardDecodeReceiptJan02 where
  eUnique:(Erows.map Prod.fst).Nodup
  kUnique:(Krows.map Prod.fst).Nodup
  ePresent:∀c,(actualIntrinsicLookupEGuardJan02 mult Erows c).isSome
  kPresent:∀l,(actualIntrinsicLookupKGuardJan02 Klocal Krows l).isSome
  eVariant:∀c,let e:=(actualIntrinsicLookupEGuardJan02 mult Erows c).get (ePresent c)
    actualOldOccupiedEVariantValid432 e.remote e.variant
  kFlags:∀l,let k:=(actualIntrinsicLookupKGuardJan02 Klocal Krows l).get (kPresent l)
    k.flags⊆k.support
  eHardIn:∀c a,a∈((actualIntrinsicLookupEGuardJan02 mult Erows c).get (ePresent c)).hard→
    ∀i:I,(A.w.loc i).1=a→i∈Used
  eIntIn:∀c a,a∈((actualIntrinsicLookupEGuardJan02 mult Erows c).get (ePresent c)).int→
    ∀i:I,(A.w.loc i).1=a→i∈Used
  kHardIn:∀l a,a∈((actualIntrinsicLookupKGuardJan02 Klocal Krows l).get (kPresent l)).hard→
    ∀i:I,(A.w.loc i).1=a→i∈Used

/-- Deterministic checked finite guard decoder on the same
canonical Used roster. All receipts are structural and
decidable, not a numerical alpha/price or global event. -/
def actualIntrinsicGuardDecodeBuildJan02:
    Option (ActualIntrinsicGuardDecodeReceiptJan02 A mult Klocal Erows Krows):=by
  classical
  exact if hu:(Erows.map Prod.fst).Nodup∧(Krows.map Prod.fst).Nodup then
    if he:∀c,(actualIntrinsicLookupEGuardJan02 mult Erows c).isSome then
      if hk:∀l,(actualIntrinsicLookupKGuardJan02 Klocal Krows l).isSome then
        let eAt:=fun c=>(actualIntrinsicLookupEGuardJan02 mult Erows c).get (he c)
        let kAt:=fun k=>(actualIntrinsicLookupKGuardJan02 Klocal Krows k).get (hk k)
        if h:(∀c,actualOldOccupiedEVariantValid432 (eAt c).remote (eAt c).variant)∧
            (∀k,(kAt k).flags⊆(kAt k).support)∧
            (∀c a,a∈(eAt c).hard→∀i:I,(A.w.loc i).1=a→i∈Used)∧
            (∀c a,a∈(eAt c).int→∀i:I,(A.w.loc i).1=a→i∈Used)∧
            (∀k a,a∈(kAt k).hard→∀i:I,(A.w.loc i).1=a→i∈Used) then
          some ⟨hu.1,hu.2,he,hk,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
        else none
      else none
    else none
  else none

variable (R:ActualIntrinsicGuardDecodeReceiptJan02 A mult Klocal Erows Krows)
local notation "eAt" c=>(actualIntrinsicLookupEGuardJan02 mult Erows c).get (R.ePresent c)
local notation "kAt" k=>(actualIntrinsicLookupKGuardJan02 Klocal Krows k).get (R.kPresent k)

def actualIntrinsicPriorGuardFromTraceJan02:
    ActualIntrinsicPriorGuardJan02 A mult Klocal where
  ESupport c:=(eAt c).support
  Ehard c:=(eAt c).hard
  Eint c:=(eAt c).int
  remote c:=(eAt c).remote
  variant c:=(eAt c).variant
  valid:=R.eVariant
  KSupport k:=(kAt k).support
  KFlags k:=(kAt k).flags
  KFlagsSub:=R.kFlags
  Khard k:=(kAt k).hard
  EhardUsed:=R.eHardIn
  EintUsed:=R.eIntIn
  KhardUsed:=R.kHardIn

end
end Step17Source.Occupied.Marked
