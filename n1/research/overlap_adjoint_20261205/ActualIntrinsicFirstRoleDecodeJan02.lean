import ActualIntrinsicLocalAssignedNumericJan02

/-! Actual cross-primary intrinsic keys project onto the original
numbered E/K/O role, D/SL post role, and first exponent label.
Only a physical optional ticket (not a primary-dependent optional
index) remains. Its original inherited scalar is 1, since the
actual optional weight is paid separately. Malformed source
records are rejected, not removed by filterMap. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualExteriorCoefficientRead851
open OriginalActualCompletePathMatrix948
noncomputable section
variable {G E K RawSeed Ticket Chart Basis Mark:Type}
 [Fintype G][DecidableEq G][Fintype E][DecidableEq E]
 [DecidableEq K][DecidableEq RawSeed][DecidableEq Ticket]
variable (D SLog:ActualHeldPathFamily Chart G G)
local notation "DP"=>D.shape
local notation "SP"=>SLog.shape
local instance : Fintype (ActualPostGraphKey DP):=by
  letI:∀i j:G,Fintype (DP.Path i j):=DP.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SP):=by
  letI:∀i:G,Fintype (SP.Path i i):=fun i=>SP.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey DP):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SP):=Classical.decEq _
local notation "Exp"=>ActualStageExponentKey DP SP E
local notation "Key"=>Finset RawSeed⊕(K⊕(Option Ticket⊕(Exp×ℕ)))
local instance : DecidableEq Key:=Classical.decEq _

/-- Project the EXACT original numbered first exponent.
An owner or inherited K or optional role has no first factorial. -/
def actualIntrinsicFirstExponentJan02 : Key→Option Exp
  | .inr (.inr (.inr (e,_)))=>some e
  | _=>none

def actualIntrinsicLocalMultiplicityJan02(keys:List Key)(e:Exp):ℕ:=
  (keys.filterMap (actualIntrinsicFirstExponentJan02 D SLog)).count e

variable (keys:List Key)
local notation "mult"=>actualIntrinsicLocalMultiplicityJan02 D SLog keys
local notation "Role"=>ActualOldComponentInheritedRole432
  (K:=K)(Optional:=Ticket) DP SP mult

/-- The outer Option records decoder failure; the inner Option
is the original old-role projection (seed and post give none).
E copies retain their literal ordinal in the complete component. -/
def actualIntrinsicOldRoleDecodeJan02 : Key→Option (Option Role)
  | .inl _=>some none
  | .inr (.inl k)=>some (some (.inr (.inr k)))
  | .inr (.inr (.inl (some q)))=>some (some (.inr (.inl q)))
  | .inr (.inr (.inl none))=>none
  | .inr (.inr (.inr (.inl e,i)))=>
      if hi:i<mult (.inl e) then some (some (.inl ⟨e,⟨i,hi⟩⟩)) else none
  | .inr (.inr (.inr (.inr _,_)))=>some none

/-- Actual chronological post role, one anchor occurrence at
the original component key position, preserving scalar/graph tags. -/
def actualIntrinsicPostRoleDecodeJan02 : Key→ActualOldSelectedPostRole432 D SLog
  | .inr (.inr (.inr (.inr r,_)))=>some r
  | _=>none

variable [DecidableEq Basis][DecidableEq Mark]
local notation "First"=>Option (Key×Basis×Finset Mark)

/-- One actual inherited role has exactly one original
numbered first record, including an empty basis and mark.
Non-inherited keys have empty first list. A mismatched,
duplicated or absent record is not a new zero source. -/
def actualIntrinsicFirstRowDecodeJan02(k:Key)(r:List First):
    Option (Option (Role×Basis×Finset Mark)):=do
  let o←actualIntrinsicOldRoleDecodeJan02 D SLog keys k
  match o,r with
  | none,[]=>some none
  | some role,[some (k',b,I)]=>
      if k=k' then some (some (role,b,I)) else none
  | _,_=>none

/-- Ordered source decode, not an independent choice of
first basis/mark chain. All original rows must be legal. -/
def actualIntrinsicFirstRowsDecodeJan02 :
    List (Key×List First)→Option (List (Role×Basis×Finset Mark))
  | []=>some []
  | (k,r)::rs=>do
      let a←actualIntrinsicFirstRowDecodeJan02 D SLog keys k r
      let b←actualIntrinsicFirstRowsDecodeJan02 rs
      pure (match a with | none=>b | some q=>q::b)

theorem actualIntrinsicFirstRow_keepsEmptyJan02(k:Key)(role:Role)
    (b:Basis)(I:Finset Mark)
    (h:actualIntrinsicOldRoleDecodeJan02 D SLog keys k=some (some role)):
    actualIntrinsicFirstRowDecodeJan02 D SLog keys k [some (k,b,I)]=
      some (some (role,b,I)):=by
  simp [actualIntrinsicFirstRowDecodeJan02,h]

theorem actualIntrinsicFirstRow_noOldJan02(k:Key)
    (h:actualIntrinsicOldRoleDecodeJan02 D SLog keys k=some none):
    actualIntrinsicFirstRowDecodeJan02 D SLog keys k []=some none:=by
  simp [actualIntrinsicFirstRowDecodeJan02,h]

/-- Distinct ordinal copies at a given original exponent must form
one exact prefix 0,...,m-1. Any malformed or gapped local input is
rejected by its actual structural decoder before numerical read. -/
def actualIntrinsicExponentOrdinalsJan02 (keys:List Key)(e:Exp):List ℕ:=
  keys.filterMap (fun k=>match k with
    | .inr (.inr (.inr (e',j)))=>if e'=e then some j else none
    | _=>none)

def actualIntrinsicExponentCopiesLegalJan02 (keys:List Key):Prop:=
  ∀e:Exp, (actualIntrinsicExponentOrdinalsJan02 D SLog keys e).Perm
    (List.range (actualIntrinsicLocalMultiplicityJan02 D SLog keys e))


/-- The actual record order is the intrinsic full stage rank restriction
(the same order as the original global ordered list). This bundle is
computed from the literal list; it is not another independent roster. -/
structure ActualIntrinsicFirstRoleDataJan02 where
  roles:List Role
  post:List (ActualOldSelectedPostRole432 D SLog)
  exponents:List Exp
  firstBasis:List Basis
  firstMarks:List (Finset Mark)
  basisLength:firstBasis.length=roles.length
  marksLength:firstMarks.length=roles.length

def actualIntrinsicFirstRoleDataJan02 (rows:List (Key×List First)):
    Option (ActualIntrinsicFirstRoleDataJan02 (RawSeed:=RawSeed) (K:=K)
      (Ticket:=Ticket) (Basis:=Basis) (Mark:=Mark) D SLog (rows.map Prod.fst)):=by
  classical
  exact do
    let ks:=rows.map Prod.fst
    if ¬ks.Nodup ∨ ¬actualIntrinsicExponentCopiesLegalJan02 D SLog ks then none else do
      let rs←actualIntrinsicFirstRowsDecodeJan02 D SLog ks rows
      pure {
        roles:=rs.map Prod.fst
        post:=ks.map (actualIntrinsicPostRoleDecodeJan02 D SLog)
        exponents:=ks.filterMap (actualIntrinsicFirstExponentJan02 D SLog)
        firstBasis:=rs.map (fun r=>r.2.1)
        firstMarks:=rs.map (fun r=>r.2.2)
        basisLength:=by simp
        marksLength:=by simp
      }
  
end
end Step17Source.Occupied.Marked
