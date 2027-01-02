import ActualIntrinsicCanonicalPriorGeometrySourceJan02
import ActualEmittedRetainedCoarseJan02

/-! Literal previous resolved q read source entered into
the current local native whole-site geometry. Previous
integrated raw/column/incoming words do not reenter current
U. Only actual retained held links and sites of the old
emitted physical q records. Same original ordered grouping
and selected first marking, no arbitrary priorRead decoder. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {Nprev N M:ℕ+}
local instance : NeZero Nprev.val:=⟨Nprev.ne_zero⟩
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "NS"=>Slot M.val
local notation "FS"=>Slot N.val
local notation "Read"=>ActualOldPhysicalRead432 N.val M.val
local notation "PriorRead"=>ActualOldPhysicalRead432 Nprev.val N.val
local notation "Bs"=>Finset (SignedSlot FS)
variable {E K Optional Owner Mark Q:Type}[Fintype E][DecidableEq E][DecidableEq K]
  [DecidableEq Optional][DecidableEq Owner][DecidableEq Q][DecidableEq Mark]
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
local notation "Role"=>ActualOldComponentInheritedRole432 (K:=K)(Optional:=Optional) D SL mult
variable (priorShape:ActualExplicitPriorEmissionShapeJan02 Q E K Mark PriorRead)

/-- Old actual output-only emitted shape receipt. The
literal source must be output-only BEFORE current prior
decoder; it is not permitted to drop genuine old raw
reads to manufacture locality by this decoding. -/
def actualIntrinsicPriorOutputOnlyJan02:Prop:=
  ∀q∈priorShape.keys,∀I:Finset Mark,∀a∈priorShape.reads q I,
    match a with
    | .coarse _ | .coarseSite _=>True
    | _=>False

/-- Original exact whole grouped prior role read list;
historical emitted q order and first subset remain literal.
Previous q list is not duplicated as another current
selected role. -/
def actualIntrinsicLocalPriorRoleReadJan02(role:Role)(I:Finset Mark)(_b:Bs):List Read:=
  match role with
  | .inl e=>((priorShape.keys.filter
      (fun q=>decide (priorShape.emission q=.inl e.1))).flatMap
      (fun q=>priorShape.reads q I)).flatMap actualEmittedPriorDecodeJan02
  | .inr (.inr k)=>((priorShape.keys.filter
      (fun q=>decide (priorShape.emission q=.inr k))).flatMap
      (fun q=>priorShape.reads q I)).flatMap actualEmittedPriorDecodeJan02
  | .inr (.inl _)=>[]

variable (keys:List Key)(cs:List(Finset Mark×Finset Mark))(bs:List(Bs×Bs))
local notation "Roles"=>keys.filterMap (actualOldComponentInheritedRole432 D SL mult Bset Kset O)

/-- Exact actual per-key original first prior arguments on
the locally decoded ordered bank. Use all original first
roles, including zero basis and empty marks; no outside
word/assignment is needed. -/
def actualIntrinsicLocalPriorReadAtJan02(k:Key):List Read:=by
  classical
  exact if hc:cs.length=Roles.length then
    if hb:bs.length=Roles.length then
      ((List.finRange Roles.length).map fun i=>
        if actualOldComponentInheritedRole432 D SL mult Bset Kset O k=some (Roles.get i) then
          actualIntrinsicLocalPriorRoleReadJan02 D SL mult priorShape (Roles.get i)
            (cs.get ⟨i.val,hc.symm ▸ i.isLt⟩).1 (bs.get ⟨i.val,hb.symm ▸ i.isLt⟩).1
        else []).flatten
    else []
  else []

end
end Step17Source.Occupied.Marked
