import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
namespace XuGap.NativePairTorusCount947
noncomputable section
open scoped BigOperators

def valInterval (n l u:ℕ) [NeZero n]:Finset (ZMod n):=
  Finset.univ.filter (fun z=>l≤z.val ∧ z.val<u)

theorem valInterval_card (n l u:ℕ) [NeZero n]:(valInterval n l u).card≤u-l:=by
  classical
  let f:{z:ZMod n//z∈valInterval n l u}→Fin (u-l):=fun z=>
    ⟨z.1.val-l,by
      have hz:l≤z.1.val ∧ z.1.val<u:=by
        have h:=z.2
        unfold valInterval at h
        exact (Finset.mem_filter.mp h).2
      omega⟩
  have hf:Function.Injective f:=by
    intro x y h
    have hx:l≤x.1.val ∧ x.1.val<u:=by
      have h:=x.2
      unfold valInterval at h
      exact (Finset.mem_filter.mp h).2
    have hy:l≤y.1.val ∧ y.1.val<u:=by
      have h:=y.2
      unfold valInterval at h
      exact (Finset.mem_filter.mp h).2
    have he:x.1.val-l=y.1.val-l:=congrArg Fin.val h
    exact Subtype.ext (ZMod.val_injective n (by omega))
  simpa using Fintype.card_le_of_injective f hf

def cyclicNear (n r:ℕ) [NeZero n]:Finset (ZMod n):=
  valInterval n 0 r ∪ valInterval n (n-r) n

def cyclicHalf (n r:ℕ) [NeZero n]:Finset (ZMod n):=
  valInterval n (n/2-r) (n/2+r+2)

theorem cyclicNear_card (n r:ℕ) [NeZero n]:(cyclicNear n r).card≤2*r:=by
  unfold cyclicNear
  exact (Finset.card_union_le _ _).trans (by
    have h₁:=valInterval_card n 0 r
    have h₂:=valInterval_card n (n-r) n
    omega)

theorem cyclicHalf_card (n r:ℕ) [NeZero n]:(cyclicHalf n r).card≤2*r+2:=by
  unfold cyclicHalf
  exact (valInterval_card n (n/2-r) (n/2+r+2)).trans (by omega)

abbrev Grid (n:ℕ):Type:=Fin 4→ZMod n
def allCoord (n:ℕ) [NeZero n] (S:Finset (ZMod n)):Finset (Grid n):=
  Finset.univ.filter (fun x=>∀ i,x i∈S)
def oneCoord (n:ℕ) [NeZero n] (S:Finset (ZMod n)) (i:Fin 4):Finset (Grid n):=
  Finset.univ.filter (fun x=>x i∈S)

theorem allCoord_card (n:ℕ) [NeZero n] (S:Finset (ZMod n)):
    (allCoord n S).card≤S.card^4:=by
  classical
  let f:{x:Grid n//x∈allCoord n S}→(Fin 4→{z:ZMod n//z∈S}):=fun x i=>
    ⟨x.1 i,by
      have h:∀ j,x.1 j∈S:=by
        have hx:=x.2
        unfold allCoord at hx
        exact (Finset.mem_filter.mp hx).2
      exact h i⟩
  have hf:Function.Injective f:=by
    intro x y he
    apply Subtype.ext
    funext i
    exact congrArg (fun z:Fin 4→{q:ZMod n//q∈S}=>(z i).1) he
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hf

theorem oneCoord_card (n:ℕ) [NeZero n] (S:Finset (ZMod n)) (j:Fin 4):
    (oneCoord n S j).card≤S.card*n^3:=by
  classical
  let f:{x:Grid n//x∈oneCoord n S j}→({z:ZMod n//z∈S}×(Fin 3→ZMod n)):=fun x=>
    (⟨x.1 j,by
      have hx:=x.2
      unfold oneCoord at hx
      exact (Finset.mem_filter.mp hx).2⟩,fun i=>x.1 (j.succAbove i))
  have hf:Function.Injective f:=by
    intro x y he
    apply Subtype.ext
    funext i
    by_cases hij:i=j
    · subst i
      exact congrArg (fun z:{q:ZMod n//q∈S}×(Fin 3→ZMod n)=>z.1.1) he
    · obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hij
      exact congrArg (fun z:{q:ZMod n//q∈S}×(Fin 3→ZMod n)=>z.2 k) he
  simpa [Fintype.card_prod,Fintype.card_fun,ZMod.card] using Fintype.card_le_of_injective f hf

def badDifferences (n r:ℕ) [NeZero n]:Finset (Grid n):=
  allCoord n (cyclicNear n r) ∪
    Finset.univ.biUnion (fun j:Fin 4=>oneCoord n (cyclicHalf n r) j)

theorem badDifferences_card (n r:ℕ) [NeZero n]:
    (badDifferences n r).card≤(2*r)^4+4*(2*r+2)*n^3:=by
  unfold badDifferences
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add
  · exact (allCoord_card n _).trans (Nat.pow_le_pow_left (cyclicNear_card n r) _)
  · have h:=Finset.card_biUnion_le_card_mul (Finset.univ:Finset (Fin 4))
      (fun j=>oneCoord n (cyclicHalf n r) j) ((2*r+2)*n^3)
      (fun j _=>(oneCoord_card n _ j).trans (Nat.mul_le_mul_right _ (cyclicHalf_card n r)))
    simpa [mul_assoc] using h

def safePair (n r:ℕ) [NeZero n] (x y:Grid n):Bool:=
  decide ((y-x)∉badDifferences n r)

theorem badPair_card (n r:ℕ) [NeZero n]:
    (Finset.univ.filter (fun z:Grid n×Grid n=>safePair n r z.1 z.2=false)).card≤
      n^4*((2*r)^4+4*(2*r+2)*n^3):=by
  classical
  let B:=Finset.univ.filter (fun z:Grid n×Grid n=>safePair n r z.1 z.2=false)
  let f:{z:Grid n×Grid n//z∈B}→Grid n×{y:Grid n//y∈badDifferences n r}:=fun z=>
    (z.1.1,⟨z.1.2-z.1.1,by simpa [B,safePair] using z.2⟩)
  have hf:Function.Injective f:=by
    intro x y he
    have h1:x.1.1=y.1.1:=congrArg (fun z:Grid n×{q:Grid n//q∈badDifferences n r}=>z.1) he
    have h2:x.1.2-x.1.1=y.1.2-y.1.1:=congrArg (fun z:Grid n×{q:Grid n//q∈badDifferences n r}=>z.2.1) he
    apply Subtype.ext
    exact Prod.ext h1 (by rw [h1] at h2;exact sub_left_inj.mp h2)
  have hc:B.card≤n^4*(badDifferences n r).card:=by
    simpa [Fintype.card_prod,Fintype.card_fun,ZMod.card] using Fintype.card_le_of_injective f hf
  exact hc.trans (Nat.mul_le_mul_left _ (badDifferences_card n r))

end
end XuGap.NativePairTorusCount947
#print axioms XuGap.NativePairTorusCount947.valInterval_card
#print axioms XuGap.NativePairTorusCount947.cyclicNear_card
#print axioms XuGap.NativePairTorusCount947.cyclicHalf_card
#print axioms XuGap.NativePairTorusCount947.allCoord_card
#print axioms XuGap.NativePairTorusCount947.oneCoord_card
#print axioms XuGap.NativePairTorusCount947.badDifferences_card
#print axioms XuGap.NativePairTorusCount947.badPair_card
