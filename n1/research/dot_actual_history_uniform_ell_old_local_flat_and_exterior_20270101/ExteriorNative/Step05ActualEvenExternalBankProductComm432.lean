import Step05ActualCombinedEvenExteriorMonomialSwap432
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.LinearAlgebra.Finsupp.Defs

/-! Literal original external product definitions after the actual
cross-count core split, and exact even-word-bank commutativity. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {E O:Type}[LinearOrder E][Fintype E][LinearOrder O][Fintype O]
local notation "Ext" => ExteriorAlgebra ℂ (O→₀ℂ)

def actualExternalProductSign (odd:E→Bool) (I J:Finset E):ℂ:=
  (-1:ℂ)^(actualExternalCrossCount odd I J)

def actualEvaluatedExternalProduct (odd:E→Bool) (F G:Finset E→Ext) (S:Finset E):Ext:=
  ∑I:Finset E,∑J:Finset E,
    if Disjoint I J ∧ I∪J=S then actualExternalProductSign odd I J • (F I*G J) else 0

abbrev ActualExteriorWordTerm432 (O:Type*) := ℂ×List (O→₀ℂ)

def actualExteriorWordTermValue432 (t:ActualExteriorWordTerm432 O):Ext:=
  t.1 • actualExteriorVectorWord432 t.2

def actualExteriorWordTermSum432 (l:List (ActualExteriorWordTerm432 O)):Ext:=
  (l.map actualExteriorWordTermValue432).sum

theorem actualParityTermSwap432 (odd:E→Bool)(I J:Finset E)
    (hd:Disjoint I J)(a b:ActualExteriorWordTerm432 O)
    (ha:a.2.length%2=actualExternalOddCount432 odd I%2)
    (hb:b.2.length%2=actualExternalOddCount432 odd J%2):
    actualExternalProductSign odd I J •
      (actualExteriorWordTermValue432 a*actualExteriorWordTermValue432 b)=
    actualExternalProductSign odd J I •
      (actualExteriorWordTermValue432 b*actualExteriorWordTermValue432 a):=by
  have h:=actualCombinedEvenExteriorMonomialSwap432 odd I J hd a.2 b.2 ha hb
  unfold actualExteriorWordTermValue432 actualExternalProductSign
  rw [smul_mul_smul_comm,smul_mul_smul_comm,smul_comm ((-1:ℂ)^_) (a.1*b.1),
      smul_comm ((-1:ℂ)^_) (b.1*a.1),mul_comm b.1 a.1,h]

theorem actualParityTermListSwap432 (odd:E→Bool)(I J:Finset E)
    (hd:Disjoint I J)(a:ActualExteriorWordTerm432 O)(l:List (ActualExteriorWordTerm432 O))
    (ha:a.2.length%2=actualExternalOddCount432 odd I%2)
    (hl:∀b∈l,b.2.length%2=actualExternalOddCount432 odd J%2):
    actualExternalProductSign odd I J •
      (actualExteriorWordTermValue432 a*actualExteriorWordTermSum432 l)=
    actualExternalProductSign odd J I •
      (actualExteriorWordTermSum432 l*actualExteriorWordTermValue432 a):=by
  induction l with
  | nil=>simp [actualExteriorWordTermSum432]
  | cons b l ih=>
    simp only [actualExteriorWordTermSum432,List.map_cons,List.sum_cons,mul_add,add_mul,smul_add]
    rw [actualParityTermSwap432 odd I J hd a b ha (hl b (by simp))]
    rw [show (l.map actualExteriorWordTermValue432).sum=actualExteriorWordTermSum432 l from rfl]
    rw [ih (fun b hb=>hl b (by simp [hb]))]

theorem actualParityTermSumsSwap432 (odd:E→Bool)(I J:Finset E)
    (hd:Disjoint I J)(l r:List (ActualExteriorWordTerm432 O))
    (hl:∀a∈l,a.2.length%2=actualExternalOddCount432 odd I%2)
    (hr:∀b∈r,b.2.length%2=actualExternalOddCount432 odd J%2):
    actualExternalProductSign odd I J •
      (actualExteriorWordTermSum432 l*actualExteriorWordTermSum432 r)=
    actualExternalProductSign odd J I •
      (actualExteriorWordTermSum432 r*actualExteriorWordTermSum432 l):=by
  induction l with
  | nil=>simp [actualExteriorWordTermSum432]
  | cons a l ih=>
    change _ • ((actualExteriorWordTermValue432 a+actualExteriorWordTermSum432 l)*
      actualExteriorWordTermSum432 r)=_ • (actualExteriorWordTermSum432 r*
      (actualExteriorWordTermValue432 a+actualExteriorWordTermSum432 l))
    rw [add_mul,mul_add,smul_add,smul_add,actualParityTermListSwap432 odd I J hd a r
      (hl a (by simp)) hr,ih (fun a ha=>hl a (by simp [ha]))]

def actualEvenExternalBank432 (odd:E→Bool)(F:Finset E→Ext):Prop:=
  ∀I,∃l:List (ActualExteriorWordTerm432 O),F I=actualExteriorWordTermSum432 l ∧
    ∀a∈l,a.2.length%2=actualExternalOddCount432 odd I%2

theorem actualEvenExternalBankProductComm432 (odd:E→Bool)(F G:Finset E→Ext)
    (hF:actualEvenExternalBank432 odd F)(hG:actualEvenExternalBank432 odd G)(S:Finset E):
    actualEvaluatedExternalProduct odd F G S=actualEvaluatedExternalProduct odd G F S:=by
  classical
  unfold actualEvaluatedExternalProduct
  rw [Finset.sum_comm (s:=(Finset.univ:Finset (Finset E))) (t:=Finset.univ)]
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro J _
  by_cases h:Disjoint I J ∧ I∪J=S
  · have h':Disjoint J I ∧ J∪I=S:=⟨h.1.symm,by rw [Finset.union_comm,h.2]⟩
    rw [if_pos h,if_pos h']
    obtain ⟨l,hl,hlp⟩:=hF J
    obtain ⟨r,hr,hrp⟩:=hG I
    rw [hl,hr,actualParityTermSumsSwap432 odd J I h'.1 l r hlp hrp]
  · have h':¬(Disjoint J I ∧ J∪I=S):=fun hj=>h ⟨hj.1.symm,by rw [Finset.union_comm,hj.2]⟩
    rw [if_neg h,if_neg h']

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualEvenExternalBankProductComm432

