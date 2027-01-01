import Step05ActualCombinedEvenExteriorMonomialSwap432
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Lean.Elab.Tactic.Omega

/-! Original whole raw centering uses changeForm with a zero
quadratic change. Exact finite contraction roster preserves the
numbered original word's parity; reversal handled separately. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open CliffordAlgebra
open scoped BigOperators
variable {V:Type*}[AddCommGroup V][Module ℂ V]
local notation "Ext" => ExteriorAlgebra ℂ V
local notation "ι" => ExteriorAlgebra.ι ℂ

abbrev ActualRawCenterWordTerm432 (V:Type*):=ℂ×List V

def actualRawCenterTermValue432 (t:ActualRawCenterWordTerm432 V):Ext:=
  t.1 • actualExteriorVectorWord432 t.2

def actualRawCenterTermSum432 (l:List (ActualRawCenterWordTerm432 V)):Ext:=
  (l.map actualRawCenterTermValue432).sum

def actualRawCenterTermScale432 (c:ℂ)(t:ActualRawCenterWordTerm432 V):
    ActualRawCenterWordTerm432 V:=(c*t.1,t.2)

def actualRawCenterTermPrepend432 (v:V)(t:ActualRawCenterWordTerm432 V):
    ActualRawCenterWordTerm432 V:=(t.1,v::t.2)

theorem actualRawCenterTermScaleValue432 (c:ℂ)(t:ActualRawCenterWordTerm432 V):
    actualRawCenterTermValue432 (actualRawCenterTermScale432 c t)=
      c • actualRawCenterTermValue432 t:=by
  simp [actualRawCenterTermValue432,actualRawCenterTermScale432,smul_smul]

theorem actualRawCenterTermPrependValue432 (v:V)(t:ActualRawCenterWordTerm432 V):
    actualRawCenterTermValue432 (actualRawCenterTermPrepend432 v t)=
      ι v*actualRawCenterTermValue432 t:=by
  simp [actualRawCenterTermPrepend432,actualRawCenterTermValue432,
    actualExteriorVectorWord432,mul_smul_comm]

theorem actualRawCenterTermScaleSum432 (c:ℂ)(l:List (ActualRawCenterWordTerm432 V)):
    actualRawCenterTermSum432 (l.map (actualRawCenterTermScale432 c))=
      c • actualRawCenterTermSum432 l:=by
  induction l with
  | nil=>simp [actualRawCenterTermSum432]
  | cons a l ih=>
    change actualRawCenterTermValue432 (actualRawCenterTermScale432 c a)+
      actualRawCenterTermSum432 (l.map (actualRawCenterTermScale432 c))=
      c • (actualRawCenterTermValue432 a+actualRawCenterTermSum432 l)
    rw [actualRawCenterTermScaleValue432,ih,smul_add]

theorem actualRawCenterTermPrependSum432 (v:V)(l:List (ActualRawCenterWordTerm432 V)):
    actualRawCenterTermSum432 (l.map (actualRawCenterTermPrepend432 v))=
      ι v*actualRawCenterTermSum432 l:=by
  induction l with
  | nil=>simp [actualRawCenterTermSum432]
  | cons a l ih=>
    change actualRawCenterTermValue432 (actualRawCenterTermPrepend432 v a)+
      actualRawCenterTermSum432 (l.map (actualRawCenterTermPrepend432 v))=
      ι v*(actualRawCenterTermValue432 a+actualRawCenterTermSum432 l)
    rw [actualRawCenterTermPrependValue432,ih,mul_add]

def actualRawCenterContractRoster432 (d:Module.Dual ℂ V):
    List V→List (ActualRawCenterWordTerm432 V)
  | []=>[]
  | v::l=>(d v,l)::(actualRawCenterContractRoster432 d l).map
      (fun t=>actualRawCenterTermScale432 (-1) (actualRawCenterTermPrepend432 v t))

theorem actualRawCenterContractRosterValue432 (d:Module.Dual ℂ V)(l:List V):
    actualRawCenterTermSum432 (actualRawCenterContractRoster432 d l)=
      contractLeft (Q:=(0:QuadraticForm ℂ V)) d (actualExteriorVectorWord432 l):=by
  induction l with
  | nil=>simp [actualRawCenterTermSum432,actualRawCenterContractRoster432,
      actualExteriorVectorWord432]
  | cons v l ih=>
    change actualRawCenterTermValue432 (d v,l)+
      actualRawCenterTermSum432 ((actualRawCenterContractRoster432 d l).map
        (fun t=>actualRawCenterTermScale432 (-1) (actualRawCenterTermPrepend432 v t)))=
        contractLeft (Q:=(0:QuadraticForm ℂ V)) d (ι v*actualExteriorVectorWord432 l)
    rw [show (actualRawCenterContractRoster432 d l).map
        (fun t=>actualRawCenterTermScale432 (-1) (actualRawCenterTermPrepend432 v t))=
      ((actualRawCenterContractRoster432 d l).map (actualRawCenterTermPrepend432 v)).map
        (actualRawCenterTermScale432 (-1)) by simp [List.map_map,Function.comp_def]]
    rw [actualRawCenterTermScaleSum432,actualRawCenterTermPrependSum432,ih,contractLeft_ι_mul]
    simp [actualRawCenterTermValue432,sub_eq_add_neg]

theorem actualRawCenterContractRosterLength432 (d:Module.Dual ℂ V)(l:List V):
    ∀t∈actualRawCenterContractRoster432 d l,t.2.length+1=l.length:=by
  induction l with
  | nil=>simp [actualRawCenterContractRoster432]
  | cons v l ih=>
    intro t ht
    rw [actualRawCenterContractRoster432,List.mem_cons] at ht
    rcases ht with rfl|ht
    · simp
    · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
      have he:=ih u hu
      simp [actualRawCenterTermScale432,actualRawCenterTermPrepend432]
      omega

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualRawCenterContractRosterValue432
#print axioms Step17Source.Occupied.HardTwo.actualRawCenterContractRosterLength432


namespace Step17Source.Occupied.HardTwo
open CliffordAlgebra
open scoped BigOperators
variable {V:Type*}[AddCommGroup V][Module ℂ V]
local notation "Ext" => ExteriorAlgebra ℂ V
local notation "ι" => ExteriorAlgebra.ι ℂ

theorem actualRawCenterTermSumAppend432 (a b:List (ActualRawCenterWordTerm432 V)):
    actualRawCenterTermSum432 (a++b)=
      actualRawCenterTermSum432 a+actualRawCenterTermSum432 b:=by
  simp [actualRawCenterTermSum432]

def actualRawCenterChangeRoster432 (B:LinearMap.BilinForm ℂ V):
    List V→List (ActualRawCenterWordTerm432 V)
  | []=>[(1,[])]
  | v::l=>
    let R:=actualRawCenterChangeRoster432 B l
    R.map (actualRawCenterTermPrepend432 v)++
      R.flatMap fun t=>(actualRawCenterContractRoster432 (B v) t.2).map
        (actualRawCenterTermScale432 (-t.1))

theorem actualRawCenterChangeContractSum432 (d:Module.Dual ℂ V)
    (R:List (ActualRawCenterWordTerm432 V)):
    actualRawCenterTermSum432
      (R.flatMap fun t=>(actualRawCenterContractRoster432 d t.2).map
        (actualRawCenterTermScale432 (-t.1)))=
      -(contractLeft (Q:=(0:QuadraticForm ℂ V)) d (actualRawCenterTermSum432 R)):=by
  induction R with
  | nil=>simp [actualRawCenterTermSum432]
  | cons t R ih=>
    rw [List.flatMap_cons,actualRawCenterTermSumAppend432,actualRawCenterTermScaleSum432,
      actualRawCenterContractRosterValue432,ih]
    change _=-(contractLeft (Q:=(0:QuadraticForm ℂ V)) d
      (actualRawCenterTermValue432 t+actualRawCenterTermSum432 R))
    simp [actualRawCenterTermValue432,map_add,map_smul,neg_add,neg_smul,add_comm]

theorem actualRawCenterChangeRosterValue432 (B:LinearMap.BilinForm ℂ V)
    (hB:B.toQuadraticMap=(0:QuadraticForm ℂ V)-0)(l:List V):
    actualRawCenterTermSum432 (actualRawCenterChangeRoster432 B l)=
      changeForm hB (actualExteriorVectorWord432 l):=by
  induction l with
  | nil=>simp [actualRawCenterChangeRoster432,actualRawCenterTermSum432,
      actualRawCenterTermValue432,actualExteriorVectorWord432]
  | cons v l ih=>
    rw [actualRawCenterChangeRoster432,actualRawCenterTermSumAppend432,
      actualRawCenterTermPrependSum432,actualRawCenterChangeContractSum432,ih]
    change _=changeForm hB (ι v*actualExteriorVectorWord432 l)
    rw [changeForm_ι_mul]
    exact (sub_eq_add_neg _ _).symm

theorem actualRawCenterChangeRosterParity432 (B:LinearMap.BilinForm ℂ V)(l:List V):
    ∀t∈actualRawCenterChangeRoster432 B l,t.2.length%2=l.length%2:=by
  induction l with
  | nil=>simp [actualRawCenterChangeRoster432]
  | cons v l ih=>
    intro t ht
    rw [actualRawCenterChangeRoster432,List.mem_append] at ht
    rcases ht with ht|ht
    · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
      have he:=ih u hu
      simp [actualRawCenterTermPrepend432]
      omega
    · obtain ⟨u,hu,hm⟩:=List.mem_flatMap.mp ht
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hm
      have hp:=ih u hu
      have hlen:=actualRawCenterContractRosterLength432 (B v) u.2 w hw
      simp [actualRawCenterTermScale432]
      omega

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualRawCenterChangeRosterValue432
#print axioms Step17Source.Occupied.HardTwo.actualRawCenterChangeRosterParity432

