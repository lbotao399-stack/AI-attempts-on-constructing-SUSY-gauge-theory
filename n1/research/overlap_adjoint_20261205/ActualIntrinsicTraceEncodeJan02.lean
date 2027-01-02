import ActualIntrinsicStaticLeafDecodeJan02

/-! Finite encoding of the exact realized structural role fields into
the fixed potential grammar. Invalid/malformed rows reject; no
numerical coefficient or nonzero test appears in this encoder. -/
noncomputable section
namespace Step17Source.Occupied.IntrinsicStageJan02
open Step17Source.Occupied.Marked

variable {Seed K Ticket Exp FineSite FineLink CoarseSite CoarseLink Read Basis Mark AbsLabel Region:Type}
 [Fintype Seed][DecidableEq Seed][DecidableEq K][DecidableEq Ticket]
 [Fintype Exp][DecidableEq Exp][Fintype FineSite][DecidableEq FineSite]
 [Fintype FineLink][DecidableEq FineLink][Fintype CoarseSite][DecidableEq CoarseSite]
 [Fintype CoarseLink][DecidableEq CoarseLink][Fintype Read][DecidableEq Read]
 [Fintype Basis][DecidableEq Basis][Fintype Mark][DecidableEq Mark]
 [Fintype AbsLabel][DecidableEq AbsLabel][DecidableEq Region]
local notation "Key" => Finset Seed⊕(K⊕(Option Ticket⊕(Exp×ℕ)))
variable (cut:Exp→ℕ)(Kall:Finset K)(Tall:Finset Ticket)
variable (regionWords:Finset Seed→Finset Region)
local notation "R" => actualPhysicalCutoffRoster cut Kall Tall (Seed:=Seed)
local notation "Row" k=>PotentialKeyData (FineSite:=FineSite)(FineLink:=FineLink)
  (CoarseSite:=CoarseSite)(Basis:=Basis)(Mark:=Mark) regionWords k

def actualStaticGuardEncode :
    ActualExplicitLocalGuardTraceJan02 FineSite FineLink →
    Option (GuardCode (FineSite:=FineSite)(FineLink:=FineLink))
  | .none=>some (.inl ())
  | .K X D hard=>some (.inr (.inr (X,D,hard)))
  | .E X hard int remote variant raw orbit oi args=>
      if args.toFinset.toList=args then
        some (.inr (.inl (X,hard,int,remote,
          (match variant with | .raw=>0 | .principal=>1 | .companion=>2),
          raw,orbit,oi,args.toFinset)))
      else none

theorem actualStaticGuardEncodeDecode
    (g:ActualExplicitLocalGuardTraceJan02 FineSite FineLink)
    (c:GuardCode (FineSite:=FineSite)(FineLink:=FineLink))
    (h:actualStaticGuardEncode g=some c):actualStaticGuardDecode c=g:=by
  cases g with
  | none => simp [actualStaticGuardEncode] at h; subst c; rfl
  | K X D hard => simp [actualStaticGuardEncode] at h; subst c; rfl
  | E X hard int remote variant raw orbit oi args =>
    unfold actualStaticGuardEncode at h
    split at h
    next hargs =>
      cases variant <;> simp at h <;> subst c <;>
        simp [actualStaticGuardDecode,hargs]
    next => simp at h

/-- An actual first record must be the sole first record of
this exact role key. Empty first basis or marks is SOME, not
the missing-role none. -/
def actualStaticFirstEncode(k:Key)
    (l:List (Option (Key×Finset Basis×Finset Mark))):
    Option (Option (Finset Basis×Finset Mark)):=
  match l with
  | []=>some none
  | [some (p,b,I)]=>if p=k then some (some (b,I)) else none
  | _=>none

/-- A merged actual owner has at most one selected region word.
The entire chosen structural word belongs to the stage grammar,
not a selected ordinal. -/
def actualStaticRegionEncode(k:Key)(l:List (Option Region)):
    Option (PotentialRegionChoice regionWords k):=
  match k with
  | .inl o=>match l with
    | []=>some none
    | [some w]=>if hw:w∈regionWords o then some (some ⟨w,hw⟩) else none
    | _=>none
  | .inr _=>if l=[] then some () else none

def actualStaticRepEncode (u:Option ℕ) :
    Option (Option (Fin (Fintype.card FineLink))) :=
  match u with
  | none=>some none
  | some j=>if h:j<Fintype.card FineLink then some (some ⟨j,h⟩) else none

def actualStaticERareEncode (u:Option (Bool×Option ℕ)) :
    Option (Option (Bool×Option (Fin (Fintype.card FineLink)))) := do
  match u with
  | none=>return none
  | some (b,j)=>
    let v←actualStaticRepEncode (FineLink:=FineLink) j
    return some (b,v)

def actualStaticRoleRowEncode(k:Key)
    (prior:List (Option (Key×Finset Basis×Finset Mark)))
    (regions:List (Option Region))
    (g:ActualExplicitLocalGuardTraceJan02 FineSite FineLink)
    (e:Option (Bool×Option ℕ))(d:Option ℕ)
    (mask:Finset CoarseSite×Finset FineLink) : Option (Row k):=do
  let first←actualStaticFirstEncode k prior
  let guard←actualStaticGuardEncode g
  let rare←actualStaticERareEncode (FineLink:=FineLink) e
  let rep←actualStaticRepEncode (FineLink:=FineLink) d
  let word←actualStaticRegionEncode regionWords k regions
  return (first,guard,rare,rep,word,mask)

/-- Every accepted first record decodes to exactly the input list,
not an additional empty role or reordered outside first. -/
theorem actualStaticFirstEncodeExact (k:Key)
    (l:List (Option (Key×Finset Basis×Finset Mark)))
    (u:Option (Finset Basis×Finset Mark))
    (h:actualStaticFirstEncode k l=some u):
    l=match u with
      | none=>[]
      | some (b,I)=>[some (k,b,I)]:=by
  cases l with
  | nil=>simp [actualStaticFirstEncode] at h; subst u; rfl
  | cons a l=>
    cases l with
    | cons b l=>simp [actualStaticFirstEncode] at h
    | nil=>
      cases a with
      | none=>simp [actualStaticFirstEncode] at h
      | some t=>
        obtain ⟨j,b,I⟩:=t
        unfold actualStaticFirstEncode at h
        split at h
        next hj=>simp at h; subst j; subst u; rfl
        next=>simp at h

theorem actualStaticRegionEncodeExact(k:Key)(l:List (Option Region))
    (u:PotentialRegionChoice regionWords k)
    (h:actualStaticRegionEncode regionWords k l=some u):
    l=match actualStaticRegionChoice regionWords k u with
      | none=>[]
      | some w=>[some w]:=by
  cases k with
  | inl o=>
    cases l with
    | nil=>simp [actualStaticRegionEncode] at h;subst u;rfl
    | cons a l=>
      cases l with
      | cons b l=>simp [actualStaticRegionEncode] at h
      | nil=>
        cases a with
        | none=>simp [actualStaticRegionEncode] at h
        | some a=>
          unfold actualStaticRegionEncode at h
          split at h
          next ha=>simp at h;subst u;rfl
          next=>simp at h
  | inr o=>
    unfold actualStaticRegionEncode at h
    split at h
    next hl=>exact hl
    next=>simp at h

theorem actualStaticRepEncodeExact(u:Option ℕ)
    (v:Option (Fin (Fintype.card FineLink)))
    (h:actualStaticRepEncode u=some v):v.map Fin.val=u:=by
  cases u with
  | none=>simp [actualStaticRepEncode] at h;subst v;rfl
  | some u=>
    unfold actualStaticRepEncode at h
    split at h
    next hu=>simp at h;subst v;rfl
    next=>simp at h

/-- The E alternative's dependent original representative
retains its exact Boolean remote/principal branch and actual
numbered position. Erasing Fin proof cannot lose a choice. -/
theorem actualStaticERareEncodeExact
    (u:Option (Bool×Option ℕ))
    (v:Option (Bool×Option (Fin (Fintype.card FineLink))))
    (h:actualStaticERareEncode u=some v):
    v.map (fun p=>(p.1,p.2.map Fin.val))=u:=by
  cases u with
  | none=>simp [actualStaticERareEncode] at h;subst v;rfl
  | some u=>
    rcases u with ⟨b,j⟩
    unfold actualStaticERareEncode at h
    cases hj:actualStaticRepEncode (FineLink:=FineLink) j with
    | none=>simp [hj] at h
    | some k=>
      simp [hj] at h
      subst v
      simp [actualStaticRepEncodeExact j k hj]

/-- A literal accepted static role row retains EVERY original
individual source field. This is the exact inverse required by
the independent actual canonical local recompiler: first
record, full chronological region word, E/K guard, both rare
ordinals and physical prior mask queries. Ordered assignment
ownership and complete raw/read geometry are replayed by their
actual separate original source compiler, not inferred from
this metadata equality alone. -/
theorem actualStaticRoleRowEncodeExactJan02(k:Key)
    (prior:List (Option (Key×Finset Basis×Finset Mark)))
    (regions:List (Option Region))
    (g:ActualExplicitLocalGuardTraceJan02 FineSite FineLink)
    (e:Option (Bool×Option ℕ))(d:Option ℕ)
    (mask:Finset CoarseSite×Finset FineLink)
    (u:Row k)
    (h:actualStaticRoleRowEncode regionWords k prior regions g e d mask=some u):
    prior=(match u.1 with | none=>[] | some (b,I)=>[some (k,b,I)])∧
    actualStaticGuardDecode u.2.1=g∧
    u.2.2.1.map (fun p=>(p.1,p.2.map Fin.val))=e∧
    u.2.2.2.1.map Fin.val=d∧
    regions=(match actualStaticRegionChoice regionWords k u.2.2.2.2.1 with
      | none=>[] | some w=>[some w])∧
    u.2.2.2.2.2=mask:=by
  classical
  unfold actualStaticRoleRowEncode at h
  cases hFirst:actualStaticFirstEncode k prior with
  | none=>simp [hFirst] at h
  | some f=>
    cases hGuard:actualStaticGuardEncode g with
    | none=>simp [hFirst,hGuard] at h
    | some G=>
      cases hE:actualStaticERareEncode (FineLink:=FineLink) e with
      | none=>simp [hFirst,hGuard,hE] at h
      | some E=>
        cases hD:actualStaticRepEncode (FineLink:=FineLink) d with
        | none=>simp [hFirst,hGuard,hE,hD] at h
        | some D=>
          cases hReg:actualStaticRegionEncode regionWords k regions with
          | none=>simp [hFirst,hGuard,hE,hD,hReg] at h
          | some W=>
            simp [hFirst,hGuard,hE,hD,hReg] at h
            subst u
            exact ⟨actualStaticFirstEncodeExact k prior f hFirst,
              actualStaticGuardEncodeDecode g G hGuard,
              actualStaticERareEncodeExact e E hE,
              actualStaticRepEncodeExact d D hD,
              actualStaticRegionEncodeExact regionWords k regions W hReg,rfl⟩

/-- Fixed finite intrinsic leaf construction, for a literal source
with all row encodings known. No global witness in the type.
All numerical legality and local-presence checks remain separate. -/
def actualStaticLeafFromRows
    (ks:Finset Key)(hks:ks⊆R∧ks.Nonempty)
    (rows:∀ k:ks, Row k.val)
    (assignment:Finset AbsLabel)
    (registry:StaticPhysicalRegistry (Seed:=Seed)(FineLink:=FineLink)
      (CoarseSite:=CoarseSite)(CoarseLink:=CoarseLink)(Read:=Read)):
    ActualStaticIntrinsicLeaf (FineSite:=FineSite)(FineLink:=FineLink)
      (CoarseSite:=CoarseSite)(CoarseLink:=CoarseLink)(Read:=Read)
      (Basis:=Basis)(Mark:=Mark)(AbsLabel:=AbsLabel) cut Kall Tall regionWords :=
  ⟨⟨ks,hks⟩,rows,assignment,registry⟩

theorem actualStaticLeafFromRowsKeys
    (ks:Finset Key)(hks:ks⊆R∧ks.Nonempty)
    (rows:∀ k:ks, Row k.val)
    (assignment:Finset AbsLabel)
    (registry:StaticPhysicalRegistry (Seed:=Seed)(FineLink:=FineLink)
      (CoarseSite:=CoarseSite)(CoarseLink:=CoarseLink)(Read:=Read)):
    (actualStaticLeafFromRows cut Kall Tall regionWords ks hks rows assignment registry).1.val=ks := rfl

end Step17Source.Occupied.IntrinsicStageJan02
