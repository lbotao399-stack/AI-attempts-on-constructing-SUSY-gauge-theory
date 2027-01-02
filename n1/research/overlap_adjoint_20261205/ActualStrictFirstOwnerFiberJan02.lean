import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Basic

namespace ActualStrictFirstOwnerFiberJan02
variable {α Γ : Type} [DecidableEq α] [DecidableEq Γ]
variable {n:ℕ}(first:Fin n→Finset α)(component:Fin n→Γ)
def globalBasis : Finset α := Finset.univ.biUnion first
def localBasis (g:Γ):Finset α :=
  (Finset.univ.filter (fun i=>component i=g)).biUnion first

theorem memGlobalBasis(x:α):x∈globalBasis first↔∃i,x∈first i:=by
  simp [globalBasis]
theorem memLocalBasis(g:Γ)(x:α):x∈localBasis first component g↔
    ∃i,component i=g∧x∈first i:=by
  simp [localBasis]

variable (hDisjoint:∀i j:Fin n,i≠j→Disjoint (first i) (first j))

noncomputable def owner(x:globalBasis first):Fin n:=
  Classical.choose ((memGlobalBasis first x.val).mp x.property)
theorem ownerMem(x:globalBasis first):x.val∈first (owner first x):=
  Classical.choose_spec ((memGlobalBasis first x.val).mp x.property)
include hDisjoint in
theorem ownerUnique(x:globalBasis first)(i:Fin n)(hi:x.val∈first i):owner first x=i:=by
  by_contra h
  exact (Finset.disjoint_left.mp (hDisjoint (owner first x) i h) (ownerMem first x) hi)

include hDisjoint in
theorem memLocalByOwner(g:Γ)(x:globalBasis first):
    x.val∈localBasis first component g↔component (owner first x)=g:=by
  rw [memLocalBasis]
  constructor
  · rintro ⟨i,hi,hx⟩
    rw [ownerUnique first hDisjoint x i hx,hi]
  · intro h
    exact ⟨owner first x,h,ownerMem first x⟩

include hDisjoint in
theorem localDisjoint(g h:Γ)(hne:g≠h):
    Disjoint (localBasis first component g) (localBasis first component h):=by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨i,hi,hm⟩:=(memLocalBasis first component g x).mp hx
  obtain ⟨j,hj,hn⟩:=(memLocalBasis first component h x).mp hy
  have hne':i≠j:=by
    intro hij
    exact hne (hi.symm.trans (hij ▸ hj))
  exact (Finset.disjoint_left.mp (hDisjoint i j hne') hm hn)

theorem localUnion [Fintype Γ]:
    (Finset.univ.biUnion (localBasis first component))=globalBasis first:=by
  ext x
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,memLocalBasis,memGlobalBasis]
  constructor
  · rintro ⟨g,i,_,hi⟩
    exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨component i,i,rfl,hi⟩
end ActualStrictFirstOwnerFiberJan02
#print axioms ActualStrictFirstOwnerFiberJan02.memGlobalBasis
#print axioms ActualStrictFirstOwnerFiberJan02.memLocalBasis
#print axioms ActualStrictFirstOwnerFiberJan02.ownerUnique
#print axioms ActualStrictFirstOwnerFiberJan02.memLocalByOwner
#print axioms ActualStrictFirstOwnerFiberJan02.localDisjoint
#print axioms ActualStrictFirstOwnerFiberJan02.localUnion
