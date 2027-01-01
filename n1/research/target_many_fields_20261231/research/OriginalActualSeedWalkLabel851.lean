import OriginalActualSeedCoverWalk851
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Tactic

/-! Generate the actual root-hit walk code from each genuine
connected selected seed set, not an assumed injective abstract
walk list. All visited labels, with their typed physical
identities, recover the selected component exactly. -/
namespace XuGap.ActualSeedCoverWalk851
open SimpleGraph
noncomputable section
variable {V Lab:Type}[Fintype V][DecidableEq V][Fintype Lab]

omit [Fintype V] [Fintype Lab] in theorem actualSeedLabelWalks (G:SimpleGraph V)(m:ℕ)(hm:0<m)
    (S:Lab→Finset V)(root:Lab→V)
    (hsize:∀l,(S l).card=m)(hroot:∀l,root l∈S l)
    (hconn:∀l,(G.induce (↑(S l):Set V)).Connected)
    (hS:Function.Injective S):
    ∃ walk:Lab→Fin (2*m-1)→V,
      Function.Injective walk ∧
      (∀l,walk l ⟨0,by omega⟩=root l) ∧
      (∀l (i:Fin (2*m-2)),G.Adj (walk l ⟨i.val,by omega⟩) (walk l ⟨i.val+1,by omega⟩)) ∧
      (∀l,Finset.univ.image (walk l)=S l):=by
  classical
  have hex (l:Lab):∃p:(G.induce (↑(S l):Set V)).Walk ⟨root l,hroot l⟩ ⟨root l,hroot l⟩,
      p.support.toFinset=Finset.univ∧p.length+2=2*m:=by
    obtain ⟨p,hcov,hlen⟩:=actualConnectedCoverWalk (G.induce (↑(S l):Set V)) (hconn l) ⟨root l,hroot l⟩
    refine ⟨p,hcov,?_⟩
    simpa [hsize l] using hlen
  choose p hcov hlen using hex
  let walk:Lab→Fin (2*m-1)→V:=fun l i=>(p l).getVert i.val
  have hvisit:∀l,Finset.univ.image (walk l)=S l:=by
    intro l
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
      exact ((p l).getVert i.val).property
    · intro hx
      letI : BEq {v:V//v∈(↑(S l):Set V)} := instBEqOfDecidableEq
      let a:{v:V//v∈(↑(S l):Set V)}:=⟨x,hx⟩
      have ha:a∈(p l).support:=by
        have hh:a∈(p l).support.toFinset:=by rw [hcov l];exact Finset.mem_univ _
        exact List.mem_toFinset.mp hh
      have hi:(p l).support.idxOf a<(p l).support.length:=List.idxOf_lt_length_of_mem ha
      rw [SimpleGraph.Walk.length_support] at hi
      have hl:=hlen l
      let i:Fin (2*m-1):=⟨(p l).support.idxOf a,by omega⟩
      refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
      change ((p l).getVert ((p l).support.idxOf a)).val=x
      exact congrArg Subtype.val ((p l).getVert_support_idxOf ha)
  refine ⟨walk,?_,?_,?_,hvisit⟩
  · intro a b hab
    apply hS
    rw [←hvisit a,←hvisit b,hab]
  · intro l
    simp [walk]
  · intro l i
    have hl:=hlen l
    exact (p l).adj_getVert_succ (i:=i.val) (by have h:=i.isLt;omega)

end
end XuGap.ActualSeedCoverWalk851
#print axioms XuGap.ActualSeedCoverWalk851.actualSeedLabelWalks
