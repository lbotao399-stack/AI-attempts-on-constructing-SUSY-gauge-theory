import Step05ActualExternalCrossCountParity432
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Complex.Basic
import Lean.Elab.Tactic.Omega

/-! One actual combined-even external/fermionic monomial swap.
Original external sign is the unchanged (-1)^actualExternalCrossCount.
Separate components' even words may be regrouped without a second sign. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {E:Type*}[LinearOrder E][Fintype E]

theorem actualExternalParitySignSwap432 (odd:E→Bool)(I J:Finset E)
    (hd:Disjoint I J)(a b:ℕ)
    (ha:a%2=actualExternalOddCount432 odd I%2)
    (hb:b%2=actualExternalOddCount432 odd J%2):
    (-1:ℂ)^actualExternalCrossCount odd I J * (-1:ℂ)^(a*b)=
      (-1:ℂ)^actualExternalCrossCount odd J I:=by
  have hc:=actualExternalCrossCount_swap432 odd I J hd
  rw [Nat.mul_assoc] at hc
  have hp:(a*b)%2=(actualExternalOddCount432 odd I*actualExternalOddCount432 odd J)%2:=by
    rw [Nat.mul_mod,ha,hb,←Nat.mul_mod]
  have hm:(actualExternalCrossCount odd I J+a*b)%2=actualExternalCrossCount odd J I%2:=by
    omega
  rw [←pow_add]
  calc
    _=(-1:ℂ)^((actualExternalCrossCount odd I J+a*b)%2):=neg_one_pow_eq_pow_mod_two _
    _=(-1:ℂ)^(actualExternalCrossCount odd J I%2):=by rw [hm]
    _=_:=(neg_one_pow_eq_pow_mod_two _).symm

variable {V:Type*}[AddCommGroup V][Module ℂ V]
local notation "Ext" => ExteriorAlgebra ℂ V
local notation "ι" => ExteriorAlgebra.ι ℂ

def actualExteriorVectorWord432 (l:List V):Ext:=(l.map ι).prod

theorem actualExteriorGeneratorWordSwap432 (v:V)(l:List V):
    ι v*actualExteriorVectorWord432 l=
      (-1:ℂ)^l.length • (actualExteriorVectorWord432 l*ι v):=by
  induction l with
  | nil=>simp [actualExteriorVectorWord432]
  | cons a l ih=>
    have h:ι v*ι a= -(ι a*ι v):=by
      exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap v a)
    simp only [actualExteriorVectorWord432,List.map_cons,List.prod_cons,List.length_cons,pow_succ]
    change ι v*(ι a*actualExteriorVectorWord432 l)=_
    rw [←mul_assoc,h,neg_mul,mul_assoc,ih,mul_smul_comm]
    rw [←neg_smul,(show (-((-1:ℂ)^l.length))=(-1:ℂ)^l.length*(-1) by simp),mul_assoc]
    rfl

theorem actualExteriorVectorWordsSwap432 (a b:List V):
    actualExteriorVectorWord432 a*actualExteriorVectorWord432 b=
      (-1:ℂ)^(a.length*b.length) • (actualExteriorVectorWord432 b*actualExteriorVectorWord432 a):=by
  induction a with
  | nil=>simp [actualExteriorVectorWord432]
  | cons v a ih=>
    change (ι v*actualExteriorVectorWord432 a)*actualExteriorVectorWord432 b=_
    rw [mul_assoc,ih,mul_smul_comm,←mul_assoc,actualExteriorGeneratorWordSwap432,
      smul_mul_assoc,smul_smul]
    simp only [actualExteriorVectorWord432,List.map_cons,List.prod_cons,List.length_cons,
      Nat.add_mul,one_mul,pow_add]
    rw [mul_assoc]

theorem actualCombinedEvenExteriorMonomialSwap432 (odd:E→Bool)(I J:Finset E)
    (hd:Disjoint I J)(a b:List V)
    (ha:a.length%2=actualExternalOddCount432 odd I%2)
    (hb:b.length%2=actualExternalOddCount432 odd J%2):
    ((-1:ℂ)^actualExternalCrossCount odd I J) •
      (actualExteriorVectorWord432 a*actualExteriorVectorWord432 b)=
    ((-1:ℂ)^actualExternalCrossCount odd J I) •
      (actualExteriorVectorWord432 b*actualExteriorVectorWord432 a):=by
  rw [actualExteriorVectorWordsSwap432,smul_smul,actualExternalParitySignSwap432 odd I J hd
    a.length b.length ha hb]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualCombinedEvenExteriorMonomialSwap432

