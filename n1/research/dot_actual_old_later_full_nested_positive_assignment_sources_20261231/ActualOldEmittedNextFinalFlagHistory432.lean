import ActualOldEmittedPriorRoleBank432
import ActualOldEmittedRolePricePartition432
import ActualOldFinalOutputFlagPredicateRead432
import ActualOldPhysicalReadToken432

/-! Original final fixed output predicate halo is NOT current
overlap/Used support. Carry its literal output plaquette reads
through the true completed connected/restore emission record,
then register those SAME stored links as next incoming raw
physical query reads. Never multiply the old predicate twice,
enlarge the current X, or replace a final emitted K by initial
owner factors. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedSeedGeometry851
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{n:ℕ}[NeZero n]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
variable {F B C K0:Type}[Fintype F][Fintype B][Fintype C][Fintype K0]
  [DecidableEq F][DecidableEq B][DecidableEq C]
variable (R:Input (n:=n)(m:=N.val)(F:=F)(B:=B)(C:=C)(K:=K0))
variable {Q E K Mark:Type}[DecidableEq E][DecidableEq K][Fintype Mark][LinearOrder Mark]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
local notation "Basis" => Finset (SignedSlot (Slot N.val))
variable (P:ActualOldEmittedPhysicalRoleSource432 (N:=N)
  (Q:=Q)(E:=E)(K:=K)(Mark:=Mark)(Read:=Read))

/-- Each q is one ORIGINAL additive complete emitted connected
log/restore source record. Its true list of prior current
fixed-output final predicate tests (regular or flagged) must
be supplied from that actual selected record. Preserve repeats
and all recorded X,D, including negative/zero roles; not a
test on the union artificially substituted for all tests. -/
structure ActualOldEmittedFinalFlagHistory432 where
  tests:Q→Finset Mark→List (Finset (NativeSite N.val)×Finset (NativeSite N.val))

variable (H:ActualOldEmittedFinalFlagHistory432 (N:=N)(Q:=Q)(Mark:=Mark))

/-- Final fixed-output halo read data, separate from the
previously fixed numerical overlap support and physical price.
These are actual stored links of the previous OUTPUT, even if
a physical link also has another already registered role. -/
def actualOldEmittedFinalFlagLinks432 (q:Q)(I:Finset Mark):List (Link N.val):=
  (H.tests q I).flatMap (fun t=>(actualOldFinalFlagOnlyReads432 R t.1).toList)

/-- Same physical native grid becomes next fine input:
the previous actual output link is now an incoming RAW token.
Use the literal stored-link index, no extra siteEquiv/shift.
The actual original cut-history re-entry must identify these
native coordinates as the same previous output field. -/
def actualOldEmittedNextFinalFlagReads432(q:Q)(I:Finset Mark):List Read:=
  (actualOldEmittedFinalFlagLinks432 R H q I).map ActualOldPhysicalRead432.raw

/-- Only the next incoming callback registry is augmented.
The signed connected coefficient already includes the genuine
previous final indicators, so its value and common positive
price are not changed or multiplied again. -/
def actualOldEmittedNextWithFinalFlagReads432:
    ActualOldEmittedPhysicalRoleSource432 (N:=N)
      (Q:=Q)(E:=E)(K:=K)(Mark:=Mark)(Read:=Read):=
  {P with reads:=fun q I=>P.reads q I++actualOldEmittedNextFinalFlagReads432 R H q I}

theorem actualOldEmittedNextWithFinalFlag_coefficient432(e:E⊕K)(I:Finset Mark)(A:Basis):
    actualOldEmittedRoleCoefficient432 (actualOldEmittedNextWithFinalFlagReads432 R P H) e I A=
      actualOldEmittedRoleCoefficient432 P e I A:=rfl

theorem actualOldEmittedNextWithFinalFlag_price432(e:E⊕K)(I:Finset Mark)(A:Basis):
    actualOldEmittedRolePrice432 (actualOldEmittedNextWithFinalFlagReads432 R P H) e I A=
      actualOldEmittedRolePrice432 P e I A:=rfl

theorem actualOldEmittedNextWithFinalFlag_reads432(e:E⊕K)(I:Finset Mark)
    (q:Q)(hq:q∈actualOldEmittedRoleKeys432 P e)(t:Finset (NativeSite N.val)×Finset (NativeSite N.val))
    (ht:t∈H.tests q I)(l:Link N.val)(hl:l∈actualOldFinalFlagOnlyReads432 R t.1):
    ActualOldPhysicalRead432.raw l∈
      actualOldEmittedRoleReads432 (actualOldEmittedNextWithFinalFlagReads432 R P H) e I:=by
  apply List.mem_flatMap.mpr
  refine ⟨q,hq,List.mem_append.mpr (Or.inr ?_)⟩
  apply List.mem_map.mpr
  refine ⟨l,?_,rfl⟩
  exact List.mem_flatMap.mpr ⟨t,ht,Finset.mem_toList.mpr hl⟩

/-- Actual per-test final guard is determined by the genuine
next raw link reads, even for changed incoming completions.
The old final V field is now input argument of this previous
factor. This is a local callback equality, not equality of
complete emitted factors from final predicates alone. -/
theorem actualOldEmittedNextFinalFlag_testLocal432(q:Q)(I:Finset Mark)
    (V':Config N.val)
    (hV:∀l∈actualOldEmittedFinalFlagLinks432 R H q I,V' l=R.V l)
    (t:Finset (NativeSite N.val)×Finset (NativeSite N.val))(ht:t∈H.tests q I):
    actualOutputBadSites ({R with V:=V'}:Input (n:=n)(m:=N.val)(F:=F)(B:=B)(C:=C)(K:=K0))∩t.1=t.2↔
      actualOutputBadSites R∩t.1=t.2:=by
  rw [actualOldFinalFlagOnlyReads_local432 R t.1 V' (fun l hl=>
    hV l (List.mem_flatMap.mpr ⟨t,ht,Finset.mem_toList.mpr hl⟩))]

end
end Step17Source.Occupied.Marked
