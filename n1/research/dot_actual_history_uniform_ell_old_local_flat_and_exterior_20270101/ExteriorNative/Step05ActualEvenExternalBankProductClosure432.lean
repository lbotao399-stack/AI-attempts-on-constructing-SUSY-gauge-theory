import Step05ActualEvenExternalBankProductComm432
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Lean.Elab.Tactic.Omega

/-! Parity closure of the literal external bank product: finite
numerical scalar expansion only, no extra physical source choice. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {E O:Type}[LinearOrder E][Fintype E][LinearOrder O][Fintype O]
local notation "Ext" => ExteriorAlgebra ℂ (O→₀ℂ)

theorem actualExternalOddCount_union432 (odd:E→Bool)(I J:Finset E)(h:Disjoint I J):
    actualExternalOddCount432 odd (I∪J)=
      actualExternalOddCount432 odd I+actualExternalOddCount432 odd J:=by
  classical
  unfold actualExternalOddCount432
  rw [Finset.filter_union,Finset.card_union_of_disjoint]
  exact h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

def actualParityWordJoin432 (c:ℂ)(a b:ActualExteriorWordTerm432 O):
    ActualExteriorWordTerm432 O:=(c*(a.1*b.1),a.2++b.2)

theorem actualParityWordJoinValue432 (c:ℂ)(a b:ActualExteriorWordTerm432 O):
    actualExteriorWordTermValue432 (actualParityWordJoin432 c a b)=
      c • (actualExteriorWordTermValue432 a*actualExteriorWordTermValue432 b):=by
  unfold actualParityWordJoin432 actualExteriorWordTermValue432 actualExteriorVectorWord432
  simp only [List.map_append,List.prod_append]
  rw [smul_mul_smul_comm,smul_smul]

def actualParityWordProduct432 (c:ℂ)(l r:List (ActualExteriorWordTerm432 O)):
    List (ActualExteriorWordTerm432 O):=
  l.flatMap fun a=>r.map (actualParityWordJoin432 c a)

theorem actualParityWordProductValue432 (c:ℂ)(l r:List (ActualExteriorWordTerm432 O)):
    actualExteriorWordTermSum432 (actualParityWordProduct432 c l r)=
      c • (actualExteriorWordTermSum432 l*actualExteriorWordTermSum432 r):=by
  have hm (a:ActualExteriorWordTerm432 O)(r:List (ActualExteriorWordTerm432 O)):
      actualExteriorWordTermSum432 (r.map (actualParityWordJoin432 c a))=
        c • (actualExteriorWordTermValue432 a*actualExteriorWordTermSum432 r):=by
    induction r with
    | nil=>simp [actualExteriorWordTermSum432]
    | cons b r ih=>
      change actualExteriorWordTermValue432 (actualParityWordJoin432 c a b)+
        actualExteriorWordTermSum432 (r.map (actualParityWordJoin432 c a))=
        c • (actualExteriorWordTermValue432 a*(actualExteriorWordTermValue432 b+
          actualExteriorWordTermSum432 r))
      rw [actualParityWordJoinValue432,ih,mul_add,smul_add]
  induction l with
  | nil=>simp [actualParityWordProduct432,actualExteriorWordTermSum432]
  | cons a l ih=>
    change actualExteriorWordTermSum432
      (r.map (actualParityWordJoin432 c a)++actualParityWordProduct432 c l r)=_
    have hadd (x y:List (ActualExteriorWordTerm432 O)):
      actualExteriorWordTermSum432 (x++y)=
        actualExteriorWordTermSum432 x+actualExteriorWordTermSum432 y:=by
      simp [actualExteriorWordTermSum432]
    rw [hadd,hm,ih]
    change _=c • ((actualExteriorWordTermValue432 a+actualExteriorWordTermSum432 l)*
      actualExteriorWordTermSum432 r)
    rw [add_mul,smul_add]

theorem actualParityWordProductParity432 (odd:E→Bool)(I J:Finset E)
    (hd:Disjoint I J)(c:ℂ)(l r:List (ActualExteriorWordTerm432 O))
    (hl:∀a∈l,a.2.length%2=actualExternalOddCount432 odd I%2)
    (hr:∀b∈r,b.2.length%2=actualExternalOddCount432 odd J%2):
    ∀t∈actualParityWordProduct432 c l r,
      t.2.length%2=actualExternalOddCount432 odd (I∪J)%2:=by
  intro t ht
  obtain ⟨a,ha,hm⟩:=List.mem_flatMap.mp ht
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hm
  simp only [actualParityWordJoin432,List.length_append,actualExternalOddCount_union432 odd I J hd]
  have h1:=hl a ha
  have h2:=hr b hb
  omega

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualParityWordProductValue432
#print axioms Step17Source.Occupied.HardTwo.actualParityWordProductParity432


namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {E O:Type}[LinearOrder E][Fintype E][LinearOrder O][Fintype O]
local notation "Ext" => ExteriorAlgebra ℂ (O→₀ℂ)

theorem actualWordParityFiniteSum432 {A:Type*}[DecidableEq A]
    (S:Finset A)(f:A→Ext)(p:ℕ)
    (h:∀a∈S,∃l:List (ActualExteriorWordTerm432 O),
      f a=actualExteriorWordTermSum432 l ∧ ∀t∈l,t.2.length%2=p):
    ∃l:List (ActualExteriorWordTerm432 O),
      (∑a∈S,f a)=actualExteriorWordTermSum432 l ∧ ∀t∈l,t.2.length%2=p:=by
  classical
  induction S using Finset.induction_on with
  | empty=>exact ⟨[],by simp [actualExteriorWordTermSum432],by simp⟩
  | @insert a S ha ih=>
    obtain ⟨l,hl,hlp⟩:=h a (Finset.mem_insert_self _ _)
    obtain ⟨r,hr,hrp⟩:=ih (fun x hx=>h x (Finset.mem_insert_of_mem hx))
    refine ⟨l++r,?_,?_⟩
    · rw [Finset.sum_insert ha,hl,hr]
      simp [actualExteriorWordTermSum432]
    · intro t ht
      rcases List.mem_append.mp ht with ht|ht
      · exact hlp t ht
      · exact hrp t ht

theorem actualEvenExternalBankProductClosed432 (odd:E→Bool)(F G:Finset E→Ext)
    (hF:actualEvenExternalBank432 odd F)(hG:actualEvenExternalBank432 odd G):
    actualEvenExternalBank432 odd (actualEvaluatedExternalProduct odd F G):=by
  classical
  intro S
  unfold actualEvaluatedExternalProduct
  apply actualWordParityFiniteSum432 Finset.univ
  intro I _
  apply actualWordParityFiniteSum432 Finset.univ
  intro J _
  by_cases h:Disjoint I J ∧ I∪J=S
  · rw [if_pos h]
    obtain ⟨l,hl,hlp⟩:=hF I
    obtain ⟨r,hr,hrp⟩:=hG J
    refine ⟨actualParityWordProduct432 (actualExternalProductSign odd I J) l r,?_,?_⟩
    · rw [hl,hr,actualParityWordProductValue432]
    · intro t ht
      rw [←h.2]
      exact actualParityWordProductParity432 odd I J h.1 _ l r hlp hrp t ht
  · rw [if_neg h]
    exact ⟨[],by simp [actualExteriorWordTermSum432],by simp⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualEvenExternalBankProductClosed432

