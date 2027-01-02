import OriginalActualNativePermPath948
/-! Strengthen the actual original permutation program receipt:
the literal bubble/prepend/chainTrans contains only swaps, hence
every current word has the same length. This licenses the actual
local ball weak square bound rather than global small curvature. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathEdit948
open scoped BigOperators
set_option maxHeartbeats 1500000

def actualOldOrdinaryOriginalOnlySwapEdit432 {p q:List Step}:Edit p q→Prop
  | .swap _ _ _ _=>True
  | .cancel _ _ _=>False
  | .insert _ _ _=>False

def actualOldOrdinaryOriginalOnlySwapChain432 {p q:List Step}:Chain p q→Prop
  | .nil _=>True
  | .cons e t=>actualOldOrdinaryOriginalOnlySwapEdit432 e ∧ actualOldOrdinaryOriginalOnlySwapChain432 t

theorem actualOldOrdinaryOriginalOnlySwapEditLength432 {p q:List Step}(e:Edit p q)
    (h:actualOldOrdinaryOriginalOnlySwapEdit432 e):p.length=q.length:=by
  cases e <;> simp_all [actualOldOrdinaryOriginalOnlySwapEdit432,List.length_append]

theorem actualOldOrdinaryOriginalOnlySwapPrepend432(s:Step){p q:List Step}(t:Chain p q)
    (h:actualOldOrdinaryOriginalOnlySwapChain432 t):
    actualOldOrdinaryOriginalOnlySwapChain432 (prependChain s t):=by
  induction t with
  | nil=>trivial
  | cons e t ih=>
    obtain ⟨he,ht⟩:=h
    constructor
    · cases e <;> simp_all [actualOldOrdinaryOriginalOnlySwapEdit432,prependEdit]
    · exact ih ht

theorem actualOldOrdinaryOriginalOnlySwapTrans432 {p q r:List Step}(t:Chain p q)(u:Chain q r)
    (h:actualOldOrdinaryOriginalOnlySwapChain432 t)(h':actualOldOrdinaryOriginalOnlySwapChain432 u):
    actualOldOrdinaryOriginalOnlySwapChain432 (chainTrans t u):=by
  induction t with
  | nil=>exact h'
  | cons e t ih=>
    exact ⟨h.1,ih u h.2 h'⟩

theorem actualOldOrdinaryOriginalOnlySwapBubble432(s:Step)(a b:List Step):
    actualOldOrdinaryOriginalOnlySwapChain432 (bubble s a b):=by
  induction a with
  | nil=>trivial
  | cons u a ih=>
    unfold bubble
    exact actualOldOrdinaryOriginalOnlySwapTrans432 _ _
      (actualOldOrdinaryOriginalOnlySwapPrepend432 u _ ih) ⟨trivial,trivial⟩

theorem actualOldOrdinaryOriginalPermOnlySwap432(p q:List Step)(h:p.Perm q):
    ∃t:Chain p q,actualOldOrdinaryOriginalOnlySwapChain432 t ∧ chainSwaps t≤p.length^2:=by
  induction q generalizing p with
  | nil=>
    have he:p=[]:=List.length_eq_zero_iff.mp (by simpa using h.length_eq)
    subst p
    exact ⟨.nil [],trivial,by simp [chainSwaps]⟩
  | cons s q ih=>
    have hm:s∈p:=h.mem_iff.mpr (by simp)
    obtain ⟨a,b,rfl⟩:=List.append_of_mem hm
    have hq:(a++b).Perm q:=(List.perm_middle.symm.trans h).cons_inv
    obtain ⟨t,ht,hc⟩:=ih (a++b) hq
    refine ⟨chainTrans (bubble s a b) (prependChain s t),
      actualOldOrdinaryOriginalOnlySwapTrans432 _ _
        (actualOldOrdinaryOriginalOnlySwapBubble432 s a b)
        (actualOldOrdinaryOriginalOnlySwapPrepend432 s t ht),?_⟩
    rw [chainTrans_swaps,prependChain_swaps,bubble_swaps]
    calc
      _≤a.length+(a++b).length^2:=Nat.add_le_add_left hc _
      _≤(a++s::b).length^2:=by
        simp only [List.length_append,List.length_cons]
        rw [show a.length+(b.length+1)=a.length+b.length+1 by omega,
          show (a.length+b.length+1)^2=(a.length+b.length)^2+2*(a.length+b.length)+1 by ring]
        omega
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalOnlySwapEditLength432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalPermOnlySwap432
