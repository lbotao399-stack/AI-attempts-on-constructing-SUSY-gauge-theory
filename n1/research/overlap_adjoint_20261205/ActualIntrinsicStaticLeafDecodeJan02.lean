import ActualIntrinsicStaticLeafCarrierJan02

/-! Direct static local trace source projection. Ordered
first records are decoded from actual key rank, not outside
global numbering. Read/Raw/Z and support fields remain
finite sets, and actual primitive local compiler must
reconstruct them exactly. No global image/reference witness. -/
namespace Step17Source.Occupied.IntrinsicStageJan02
noncomputable section
variable {Seed K Ticket Exp FineSite FineLink CoarseSite CoarseLink Read Basis Mark AbsLabel Region:Type*}
 [Fintype Seed][DecidableEq Seed][DecidableEq K][DecidableEq Ticket]
 [Fintype Exp][DecidableEq Exp]
 [Fintype FineSite][DecidableEq FineSite][Fintype FineLink][DecidableEq FineLink]
 [Fintype CoarseSite][DecidableEq CoarseSite][Fintype CoarseLink][DecidableEq CoarseLink]
 [Fintype Read][DecidableEq Read][Fintype Basis][Fintype Mark][DecidableEq Mark]
 [Fintype AbsLabel][DecidableEq AbsLabel]
variable (cut:Exp→ℕ)(Kall:Finset K)(Tall:Finset Ticket)
variable (regionWords:Finset Seed→Finset Region)
local notation "R"=>actualPhysicalCutoffRoster cut Kall Tall (Seed:=Seed)
local notation "Key"=>Finset Seed⊕(K⊕(Option Ticket⊕(Exp×ℕ)))
local notation "Leaf"=>ActualStaticIntrinsicLeaf (FineSite:=FineSite)(FineLink:=FineLink)
  (CoarseSite:=CoarseSite)(CoarseLink:=CoarseLink)(Read:=Read)
  (Basis:=Basis)(Mark:=Mark)(AbsLabel:=AbsLabel) cut Kall Tall regionWords
variable (s:Leaf)
local notation "ordered"=>actualStaticIntrinsicKeyOrder cut Kall Tall regionWords s
local notation "data"=>s.2.1
local notation "reg"=>s.2.2.2

/-- Exact physical local key order. The actual true first
records are the first option at each role; original empty
basis/mark remains a real SOME record. -/
def actualStaticIntrinsicFirstRecords:
    List (Key×List (Option (Key×Finset Basis×Finset Mark))):=
  ordered.map (fun k=>(k.val,match (data k).1 with
    | none=>[]
    | some (b,I)=>[some (k.val,b,I)]))

/-- Literal static row roster equals exactly the selected physical
subset. Fixed-rank sort does not change membership or multiplicity. -/
theorem actualStaticIntrinsicFirstRecordsKeysExactJan02:
    ((actualStaticIntrinsicFirstRecords cut Kall Tall regionWords s).map Prod.fst).toFinset=
      s.1.val:=by
  classical
  unfold actualStaticIntrinsicFirstRecords
  simp only [List.map_map,Function.comp_def]
  change (ordered.map Subtype.val).toFinset=s.1.val
  ext k
  simp only [List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨q,_,rfl⟩
    exact q.property
  · intro hk
    let q:s.1.val:=⟨k,hk⟩
    have hq:q∈ordered:=by
      unfold actualStaticIntrinsicKeyOrder
      exact (List.mergeSort_perm _ _).mem_iff.mpr
        (Finset.mem_toList.mpr (Finset.mem_univ _))
    exact ⟨q,hq,rfl⟩

theorem actualStaticIntrinsicFirstRecordsKeysNodupJan02:
    ((actualStaticIntrinsicFirstRecords cut Kall Tall regionWords s).map Prod.fst).Nodup:=by
  classical
  unfold actualStaticIntrinsicFirstRecords
  simp only [List.map_map,Function.comp_def]
  change (ordered.map Subtype.val).Nodup
  have hn:ordered.Nodup:=
    (List.mergeSort_perm _ _).symm.nodup (Finset.nodup_toList _)
  exact hn.map Subtype.val_injective


def actualStaticIntrinsicOwnerKeys:Finset (Finset Seed):=
  (s.1.val.toList.filterMap (fun k=>match k with | .inl o=>some o | _=>none)).toFinset
def actualStaticIntrinsicOwnerUnion:Finset Seed:=
  (actualStaticIntrinsicOwnerKeys cut Kall Tall regionWords s).biUnion id
def actualStaticIntrinsicKKeys:Finset K:=
  (s.1.val.toList.filterMap (fun k=>match k with | .inr (.inl q)=>some q | _=>none)).toFinset
def actualStaticIntrinsicOptionalKeys:Finset Ticket:=
  (s.1.val.toList.filterMap (fun k=>match k with
    | .inr (.inr (.inl (some q)))=>some q | _=>none)).toFinset

/-- Actual finite guard shape, recovering the original
fresh literal distinct active rare argument list.
Numbered old role and complete Used source checks are
rerun on this same record. -/
def actualStaticGuardDecode:
    GuardCode (FineSite:=FineSite)(FineLink:=FineLink)→
    ActualExplicitLocalGuardTraceJan02 FineSite FineLink
  | .inl _=>.none
  | .inr (.inl (X,h,t,b,v,raw,orbit,oi,args))=>
      .E X h t b (if v.val=0 then .raw else if v.val=1 then .principal else .companion)
        raw orbit oi args.toList
  | .inr (.inr (X,D,h))=>.K X D h

def actualStaticIntrinsicGuardRows:
    List (Key×ActualExplicitLocalGuardTraceJan02 FineSite FineLink×
      Option (Bool×Option ℕ)×Option ℕ):=
  ordered.map (fun k=>(k.val,actualStaticGuardDecode (data k).2.1,
    (data k).2.2.1.map (fun p=>(p.1,p.2.map Fin.val)),
    (data k).2.2.2.1.map Fin.val))

/-- The per-key actual full region choice contains only a
physical word of the finite potential grammar for that
raw owner. A non-owner key cannot choose a region word. -/
def actualStaticRegionChoice(k:Key):
    PotentialRegionChoice regionWords k→Option Region:=
  match k with
  | .inl _=>fun p=>p.map Subtype.val
  | .inr _=>fun _=>none

def actualStaticIntrinsicRegionWords:List Region:=
  ordered.filterMap (fun k=>actualStaticRegionChoice regionWords k.val (data k).2.2.2.2.1)


/-- Actual deterministic per-key original mask query code. It
must be reproduced exactly by the local physical E/K source
recompiler before presence; no other mask code is another
physical coefficient or an independent choice. -/
def actualStaticIntrinsicPriorMaskQueries:
    List (Key×(Finset CoarseSite×Finset FineLink)):=
  ordered.map (fun k=>(k.val,(data k).2.2.2.2.2))

/-- Exact local structural recompiler test: every deterministic
queried site/link pair agrees, and no unused key row is added. -/
def actualStaticIntrinsicPriorMaskQueriesLegal
    (recomputed:Key→Finset CoarseSite×Finset FineLink):Prop:=
  ∀k:s.1.val,(data k).2.2.2.2.2=recomputed k.val
/-- Actual assigned physical input roster as an unordered
set only for local dependency membership. The original
numerical assignment decoder regenerates the canonical
ordered local two-list key from its literal signed/list
tags. Input uniqueness and generatedMatch are checked
there, not inferred merely from finite set membership. -/
def actualStaticIntrinsicAssignment:Finset AbsLabel:=s.2.2.1

def actualStaticIntrinsicX:Finset CoarseSite:=reg.1
def actualStaticIntrinsicD:Finset CoarseSite:=reg.2.1
def actualStaticIntrinsicReads:Finset Read:=reg.2.2.1
def actualStaticIntrinsicRaw:Finset FineLink:=reg.2.2.2.1
def actualStaticIntrinsicHeldCurrent:Finset CoarseLink:=reg.2.2.2.2.1
def actualStaticIntrinsicHeldEmitted:Finset CoarseLink:=reg.2.2.2.2.2.1
def actualStaticIntrinsicZ:Finset (FineLink×Fin 3):=reg.2.2.2.2.2.2.1
def actualStaticIntrinsicSeedQueries:Finset Seed:=reg.2.2.2.2.2.2.2

/-- Positive mark groups are the original first subsets
in the original local key order. No independent partition
input. Empty first marks remain first records, but are
omitted from the actual activity's nonempty group list. -/
def actualStaticIntrinsicMarkedGroups:List (Finset Mark):=
  (ordered.filterMap (fun k=>(data k).1.map Prod.snd)).filter
    (fun I=>I.Nonempty)

theorem actualStaticIntrinsicMarkedGroupsNonempty(I:Finset Mark)
    (h:I∈actualStaticIntrinsicMarkedGroups cut Kall Tall regionWords s):I.Nonempty:=by
  classical
  exact (List.mem_filter.mp h).2

/-- These fixed shape tests depend on the immutable
static label alone, never on global primary admission.
The true local physical presence checks (actual own
flags, seed geometry, source role legality) are separate. -/
def actualStaticIntrinsicShapeLegal:Prop:=
  (actualStaticIntrinsicX cut Kall Tall regionWords s).Nonempty ∧
  actualStaticIntrinsicD cut Kall Tall regionWords s⊆actualStaticIntrinsicX cut Kall Tall regionWords s ∧
  (actualStaticIntrinsicMarkedGroups cut Kall Tall regionWords s).Pairwise Disjoint

/-- Fixed finite valid-shape leaf carrier. A potential
shape that does not admit local physical sources has
zero activity, not an absent global-witness label. -/
abbrev ActualStaticIntrinsicShapeLeaf:Type:=
  {s:Leaf//actualStaticIntrinsicShapeLegal cut Kall Tall regionWords s}
noncomputable instance actualStaticIntrinsicShapeLeafFinite:
    Fintype (ActualStaticIntrinsicShapeLeaf (FineSite:=FineSite)(FineLink:=FineLink)
      (CoarseSite:=CoarseSite)(CoarseLink:=CoarseLink)(Read:=Read)
      (Basis:=Basis)(Mark:=Mark)(AbsLabel:=AbsLabel) cut Kall Tall regionWords):=by
  classical
  unfold ActualStaticIntrinsicShapeLeaf
  infer_instance

end
end Step17Source.Occupied.IntrinsicStageJan02
