import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! Strict exact finite provenance chain. This reproduces the
literal recurrence of actualOldValidBasisProvenance432 at any
Finset coordinate type (basis or external marked subset).
The first bases determine all cumulative remainders. Local
component role-fibers are a bijective reindex of the numbered
global first bases, not a marginal sum over global completions.
Application to the native actual source needs its original
role-label and component incidence registration. -/
namespace ActualExplicitProvenanceChainFiberJan02
variable {α : Type*} [DecidableEq α]
abbrev Basis := Finset α

def basisUnion : List (Basis (α:=α)) → Basis (α:=α) :=
  List.foldr (· ∪ ·) ∅

def valid : Basis (α:=α) → List (Basis (α:=α) × Basis (α:=α)) → Prop
  | A,[]=>A=∅
  | A,(B,C)::bs=>Disjoint B C∧B∪C=A∧valid C bs

def fromFirst : List (Basis (α:=α))→List (Basis (α:=α)×Basis (α:=α))
  | []=>[]
  | b::bs=>(b,basisUnion bs)::fromFirst bs

theorem mem_basisUnion (x:α)(bs:List (Basis (α:=α))):
    x∈basisUnion bs↔∃b∈bs,x∈b:=by
  induction bs with
  | nil=>simp [basisUnion]
  | cons b bs ih=>
    change x∈b∪basisUnion bs↔_
    rw [Finset.mem_union,ih]
    simp only [List.mem_cons]
    constructor
    · rintro (hb|⟨c,hc,hx⟩)
      · exact ⟨b,Or.inl rfl,hb⟩
      · exact ⟨c,Or.inr hc,hx⟩
    · rintro ⟨c,(rfl|hc),hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨c,hc,hx⟩

theorem disjoint_basisUnion {b:Basis (α:=α)}{bs:List (Basis (α:=α))}
    (h:∀c∈bs,Disjoint b c):Disjoint b (basisUnion bs):=by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨c,hc,hx'⟩:=(mem_basisUnion x bs).mp hy
  exact Finset.disjoint_left.mp (h c hc) hx hx'

theorem validFirstProjection {A:Basis (α:=α)}
    {bs:List (Basis (α:=α)×Basis (α:=α))}(h:valid A bs):
    basisUnion (bs.map Prod.fst)=A:=by
  induction bs generalizing A with
  | nil=>exact h.symm
  | cons bc bs ih=>
    rcases bc with ⟨b,c⟩
    rcases h with ⟨_,hU,hT⟩
    change b∪basisUnion (bs.map Prod.fst)=A
    rw [ih hT,hU]

theorem validChainUnique {A:Basis (α:=α)}
    {bs:List (Basis (α:=α)×Basis (α:=α))}(h:valid A bs):
    fromFirst (bs.map Prod.fst)=bs:=by
  induction bs generalizing A with
  | nil=>rfl
  | cons bc bs ih=>
    rcases bc with ⟨b,c⟩
    rcases h with ⟨_,_,hT⟩
    change (b,basisUnion (bs.map Prod.fst))::fromFirst (bs.map Prod.fst)=(b,c)::bs
    rw [validFirstProjection hT,ih hT]

theorem fromFirst_valid (bs:List (Basis (α:=α)))(h:bs.Pairwise Disjoint):
    valid (basisUnion bs) (fromFirst bs):=by
  induction bs with
  | nil=>rfl
  | cons b bs ih=>
    rw [List.pairwise_cons] at h
    exact ⟨disjoint_basisUnion h.1,rfl,ih h.2⟩

theorem fromFirst_projection (bs:List (Basis (α:=α))):
    (fromFirst bs).map Prod.fst=bs:=by
  induction bs with
  | nil=>rfl
  | cons b bs ih=>simp [fromFirst,ih]

section Fiber
variable {ι Γ β:Type*}(component:ι→Γ)

/-- One original numbered global first-basis (or mark/subset,
word occurrence, selected route) at each role is exactly a
dependent family indexed by its actual component fiber. -/
def roleFiberEquiv :
    (ι→β)≃(∀g:Γ,{i:ι//component i=g}→β) where
  toFun a _ i:=a i.val
  invFun a i:=a (component i) ⟨i,rfl⟩
  left_inv _:=rfl
  right_inv a:=by
    funext g i
    rcases i with ⟨i,h⟩
    subst g
    rfl

theorem roleFiber_reassemble (a:∀g:Γ,{i:ι//component i=g}→β):
    ∀g (i:{i:ι//component i=g}),
      (roleFiberEquiv component).symm a i.val=a g i:=by
  intro g i
  rcases i with ⟨i,h⟩
  subst g
  rfl

theorem allDistinct_fromFiber {a:ι→Basis (α:=α)}
    (hLocal:∀i j,i≠j→component i=component j→Disjoint (a i) (a j))
    (hCross:∀i j,component i≠component j→Disjoint (a i) (a j)):
    ∀i j,i≠j→Disjoint (a i) (a j):=by
  intro i j hij
  by_cases h:component i=component j
  · exact hLocal i j hij h
  · exact hCross i j h
end Fiber

end ActualExplicitProvenanceChainFiberJan02
#print axioms ActualExplicitProvenanceChainFiberJan02.mem_basisUnion
#print axioms ActualExplicitProvenanceChainFiberJan02.validFirstProjection
#print axioms ActualExplicitProvenanceChainFiberJan02.validChainUnique
#print axioms ActualExplicitProvenanceChainFiberJan02.fromFirst_valid
#print axioms ActualExplicitProvenanceChainFiberJan02.fromFirst_projection
#print axioms ActualExplicitProvenanceChainFiberJan02.roleFiberEquiv
#print axioms ActualExplicitProvenanceChainFiberJan02.roleFiber_reassemble
#print axioms ActualExplicitProvenanceChainFiberJan02.allDistinct_fromFiber
