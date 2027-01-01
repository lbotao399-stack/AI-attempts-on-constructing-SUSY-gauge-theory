import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! Proof-only pair-path attachment retraction. True original gas
vertices remain exactly V; an auxiliary path vertex carries no
factor/divisor. Assigning a complete path packet to either genuine
endpoint owner preserves connected components of original V.
Physical guard ownership does NOT move. Source-only. -/
namespace Step17Source.Occupied.Marked
open Relation
noncomputable section
variable {V P X:Type}[Fintype P][DecidableEq V][DecidableEq X]
variable (base:V→Finset X)(path:P→Finset X)(own:P→V)

def actualOldAuxPathSupport432:V⊕P→Finset X
  | .inl v=>base v
  | .inr p=>path p

def actualOldAttachedPathSupport432(v:V):Finset X:=
  base v∪((Finset.univ.filter fun p:P=>own p=v).biUnion path)

def actualOldPathAttachmentRetraction432:V⊕P→V
  | .inl v=>v
  | .inr p=>own p

def actualOldSupportMeet432 {K:Type}(s:K→Finset X)(a b:K):Prop:=
  ∃x,x∈s a∧x∈s b

theorem actualOldAuxSupportSubsetAttached432(q:V⊕P):
    actualOldAuxPathSupport432 base path q⊆
      actualOldAttachedPathSupport432 base path own
        (actualOldPathAttachmentRetraction432 own q):=by
  intro x hx
  cases q with
  | inl v=>exact Finset.mem_union_left _ hx
  | inr p=>
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,hx⟩)

theorem actualOldAttachedSupportAuxWitness432(v:V)(x:X)
    (hx:x∈actualOldAttachedPathSupport432 base path own v):
    ∃q:V⊕P,actualOldPathAttachmentRetraction432 own q=v∧
      x∈actualOldAuxPathSupport432 base path q:=by
  rcases Finset.mem_union.mp hx with h|h
  · exact ⟨.inl v,rfl,h⟩
  · obtain ⟨p,hp,hx⟩:=Finset.mem_biUnion.mp h
    exact ⟨.inr p,(Finset.mem_filter.mp hp).2,hx⟩

local notation "aux" => actualOldSupportMeet432 (actualOldAuxPathSupport432 base path)
local notation "att" => actualOldSupportMeet432 (actualOldAttachedPathSupport432 base path own)
local notation "f" => actualOldPathAttachmentRetraction432 own

theorem actualOldAuxPathConnectedForward432(q q':V⊕P)
    (h:ReflTransGen aux q q'):ReflTransGen att (f q) (f q'):=by
  induction h with
  | refl=>exact .refl
  | tail h he ih=>
    obtain ⟨x,hx,hy⟩:=he
    exact ih.tail ⟨x,actualOldAuxSupportSubsetAttached432 base path own _ hx,
      actualOldAuxSupportSubsetAttached432 base path own _ hy⟩

variable (hOwner:∀p:P,actualOldSupportMeet432
  (actualOldAuxPathSupport432 base path) (.inl (own p)) (.inr p))

theorem actualOldAuxToOwner432(q:V⊕P):
    ReflTransGen aux q (.inl (f q)):=by
  cases q with
  | inl v=>exact .refl
  | inr p=>
    obtain ⟨x,hx,hy⟩:=hOwner p
    exact ReflTransGen.single ⟨x,hy,hx⟩

theorem actualOldOwnerToAux432(q:V⊕P):
    ReflTransGen aux (.inl (f q)) q:=by
  cases q with
  | inl v=>exact .refl
  | inr p=>exact ReflTransGen.single (hOwner p)

theorem actualOldAttachedEdgeAuxPath432(v w:V)(h:att v w):
    ReflTransGen aux (.inl v) (.inl w):=by
  obtain ⟨x,hx,hy⟩:=h
  obtain ⟨q,hq,hx⟩:=actualOldAttachedSupportAuxWitness432 base path own v x hx
  obtain ⟨q',hq',hy⟩:=actualOldAttachedSupportAuxWitness432 base path own w x hy
  have a:=actualOldOwnerToAux432 base path own hOwner q
  have b:=actualOldAuxToOwner432 base path own hOwner q'
  rw [hq] at a
  rw [hq'] at b
  exact (a.tail ⟨x,hx,hy⟩).trans b

theorem actualOldAttachedConnectedBackward432(v w:V)
    (h:ReflTransGen att v w):ReflTransGen aux (.inl v) (.inl w):=by
  induction h with
  | refl=>exact .refl
  | tail h he ih=>exact ih.trans (actualOldAttachedEdgeAuxPath432 base path own hOwner _ _ he)

theorem actualOldAttachedConnectedIffAux432(v w:V):
    ReflTransGen att v w↔ReflTransGen aux (.inl v) (.inl w):=
  ⟨actualOldAttachedConnectedBackward432 base path own hOwner v w,
    actualOldAuxPathConnectedForward432 base path own (.inl v) (.inl w)⟩

/-- Two genuine attachment choices for the same physical packets
give the same original vertex connected partition. -/
theorem actualOldPairAttachmentConnectedIff432
    (other:P→V)
    (hOther:∀p:P,actualOldSupportMeet432
      (actualOldAuxPathSupport432 base path) (.inl (other p)) (.inr p))
    (v w:V):
    ReflTransGen att v w↔ReflTransGen
      (actualOldSupportMeet432 (actualOldAttachedPathSupport432 base path other)) v w:=
  (actualOldAttachedConnectedIffAux432 base path own hOwner v w).trans
    (actualOldAttachedConnectedIffAux432 base path other hOther v w).symm

/-- Exact component support union, expressed pointwise to avoid
any artificial finite gas vertex or duplicate label count. This
also applies to a compatible tagged physical read-packet universe
when every chosen full packet and its actual attached owner are
the same true source (not merely projected-site equality). -/
theorem actualOldAttachedComponentSupportIffAux432(v:V)(x:X):
    (∃w:V,ReflTransGen att v w∧x∈actualOldAttachedPathSupport432 base path own w)↔
    (∃q:V⊕P,ReflTransGen aux (.inl v) q∧x∈actualOldAuxPathSupport432 base path q):=by
  constructor
  · rintro ⟨w,hw,hx⟩
    obtain ⟨q,hq,hr⟩:=actualOldAttachedSupportAuxWitness432 base path own w x hx
    have a:=actualOldAttachedConnectedBackward432 base path own hOwner v w hw
    have b:=actualOldOwnerToAux432 base path own hOwner q
    rw [hq] at b
    exact ⟨q,a.trans b,hr⟩
  · rintro ⟨q,hq,hx⟩
    exact ⟨f q,actualOldAuxPathConnectedForward432 base path own (.inl v) q hq,
      actualOldAuxSupportSubsetAttached432 base path own q hx⟩

theorem actualOldPairAttachmentComponentSupportIff432
    (other:P→V)
    (hOther:∀p:P,actualOldSupportMeet432
      (actualOldAuxPathSupport432 base path) (.inl (other p)) (.inr p))
    (v:V)(x:X):
    (∃w:V,ReflTransGen att v w∧x∈actualOldAttachedPathSupport432 base path own w)↔
    (∃w:V,ReflTransGen (actualOldSupportMeet432
      (actualOldAttachedPathSupport432 base path other)) v w∧
      x∈actualOldAttachedPathSupport432 base path other w):=
  (actualOldAttachedComponentSupportIffAux432 base path own hOwner v x).trans
    (actualOldAttachedComponentSupportIffAux432 base path other hOther v x).symm

/-- Separate true packet union, using connectivity of the actual
PROJECTED SUPPORT graph, not intersection of tagged numerical
read types. Thus matrix-only column support, explicit Z, raw
and outer tag packets remain distinct and only their literal
same-component unions are reindexed. -/
theorem actualOldAttachedComponentPayloadIffAux432
    {T:Type}[DecidableEq T](b:V→Finset T)(p:P→Finset T)(v:V)(x:T):
    (∃w:V,ReflTransGen att v w∧x∈actualOldAttachedPathSupport432 b p own w)↔
    (∃q:V⊕P,ReflTransGen aux (.inl v) q∧x∈actualOldAuxPathSupport432 b p q):=by
  constructor
  · rintro ⟨w,hw,hx⟩
    obtain ⟨q,hq,hr⟩:=actualOldAttachedSupportAuxWitness432 b p own w x hx
    have a:=actualOldAttachedConnectedBackward432 base path own hOwner v w hw
    have c:=actualOldOwnerToAux432 base path own hOwner q
    rw [hq] at c
    exact ⟨q,a.trans c,hr⟩
  · rintro ⟨q,hq,hx⟩
    exact ⟨f q,actualOldAuxPathConnectedForward432 base path own (.inl v) q hq,
      actualOldAuxSupportSubsetAttached432 b p own q hx⟩

theorem actualOldPairAttachmentComponentPayloadIff432
    {T:Type}[DecidableEq T](b:V→Finset T)(p:P→Finset T)
    (other:P→V)
    (hOther:∀p:P,actualOldSupportMeet432
      (actualOldAuxPathSupport432 base path) (.inl (other p)) (.inr p))
    (v:V)(x:T):
    (∃w:V,ReflTransGen att v w∧x∈actualOldAttachedPathSupport432 b p own w)↔
    (∃w:V,ReflTransGen (actualOldSupportMeet432
      (actualOldAttachedPathSupport432 base path other)) v w∧
      x∈actualOldAttachedPathSupport432 b p other w):=
  (actualOldAttachedComponentPayloadIffAux432 base path own hOwner b p v x).trans
    (actualOldAttachedComponentPayloadIffAux432 base path other hOther b p v x).symm

end
end Step17Source.Occupied.Marked
