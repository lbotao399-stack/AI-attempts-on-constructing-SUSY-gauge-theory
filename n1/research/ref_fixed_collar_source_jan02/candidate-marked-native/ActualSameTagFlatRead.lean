import ActualSameTagFlatOwner
/-! Candidate actual ordered flat aggregate coefficient receiver.
The complete skew identity, not individual path skew, is the premise. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Prism.SameTag
open Finset Fock Pastry Scree Tulip
open scoped BigOperators Classical
variable {κ:Type*}[Fintype κ][LinearOrder κ]
variable {I:Type*}[Fintype I][DecidableEq I]
def halfOrdered (e:I→κ)(K:I→I→ℂ):FC κ :=
  ∑ i:I,∑ j:I,((1/2:ℂ)*K i j) • (put (e i)*put (e j))

lemma halfOrdered_read (e:I→κ)(he:Function.Injective e)
    (K:I→I→ℂ)(hs:∀ i j,K j i= -K i j)(a b:I):
    portB (halfOrdered e K) (e a) (e b)=K a b:=by
  classical
  by_cases h:a=b
  · subst b
    rw [port_self]
    have hh:=hs a a
    linear_combination -hh/2
  have hab:e a≠e b:=fun z=>h (he z)
  unfold halfOrdered
  simp_rw [port_finsum,port_linear,port_put_pair,he.eq_iff,hab,or_false]
  have hj(i j:I):
      ((1/2:ℂ)*K i j)*(if i=j then 0 else
         if a=i ∧ b=j then 1 else if a=j ∧ b=i then -1 else 0)=
       (if i=a ∧ j=b then (1/2:ℂ)*K a b else 0)+
       (if i=b ∧ j=a then -(1/2:ℂ)*K b a else 0):=by
    split_ifs <;> simp_all [eq_comm] <;> ring
  simp_rw [hj,Finset.sum_add_distrib]
  simp [Finset.sum_ite,hs]
  ring

lemma halfOrdered_read_other (e:I→κ)(z:κ)(hz:∀ a,z≠e a)
    (K:I→I→ℂ)(b:κ):portB (halfOrdered e K) z b=0:=by
  classical
  unfold halfOrdered
  simp_rw [port_finsum,port_linear,port_put_pair]
  refine sum_eq_zero fun i _=>sum_eq_zero fun j _=>?_
  by_cases h:e i=e j ∨ z=b
  · simp [h]
  · simp [h,hz]

end YM.CF.Prism.SameTag

namespace YM.CF.Oath.SameTag
open Finset Fock Pastry Scree Haro Prism SU
open scoped BigOperators Classical Matrix
variable {N B:Side}
variable (u0:Ket SU.Aux)(hu0:‖u0‖=1)(b:Bool)
variable (F:Rock (mid N B)→Rock (mid N B)→Op SU.Slot)
lemma flatSame_read (hs:∀ i j,(F i j)ᵀ= -(F j i))
    (i j:Rock (mid N B))(a d:SU.Slot):
    portB (∑ p:Rock (mid N B),∑ q:Rock (mid N B),carsSame u0 b p q 1 (F p q))
      (b,(i,a)) (b,(j,d))=F i j a d:=by
  have hK(p q:Single (mid N B)):
      F q.1 p.1 q.2 p.2= -F p.1 q.1 p.2 q.2:=by
    have h:=congrFun (congrFun (hs p.1 q.1) q.2) p.2
    linear_combination -h
  simp_rw [carsSame,taxiSame_one u0 hu0,lineSame]
  have he:Function.Injective (fun p:Single (mid N B)=>(b,p):Dwell (mid N B)):=
    fun _ _ h=>congrArg Prod.snd h
  have hsum:
      (∑ p:Rock (mid N B),∑ q:Rock (mid N B),∑ a:SU.Slot,∑ d:SU.Slot,
        ((1/2:ℂ)*F p q a d) •
        (put (b,(p,a))*put (b,(q,d))))=
      Prism.SameTag.halfOrdered (fun p:Single (mid N B)=>(b,p))
        (fun p q=>F p.1 q.1 p.2 q.2):=by
    unfold Prism.SameTag.halfOrdered
    simp_rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro p _
    rw [sum_comm]
  rw [hsum]
  exact Prism.SameTag.halfOrdered_read _ he _ hK (i,a) (j,d)
end YM.CF.Oath.SameTag

namespace YM.CF.Prism.SameTag
open Finset Fock Pastry Scree
variable {κ:Type*}[Fintype κ][LinearOrder κ]
lemma port_add_exact (F H:FC κ)(i j:κ):
    portB (F+H) i j=portB F i j+portB H i j:=by
  by_cases h:i=j
  · simp [port_eq,h]
  · simp [port_eq,h,crumb_add,mul_add]
end YM.CF.Prism.SameTag

namespace YM.CF.Oath.SameTag
open Finset Fock Pastry Scree Haro Prism SU
open scoped BigOperators Classical Matrix
variable {N B:Side}
variable (u0:Ket SU.Aux)(hu0:‖u0‖=1)(tag:Bool)
variable (F:Bool→Rock (mid N B)→Rock (mid N B)→Op SU.Slot)
variable (H:Rock (mid N B)→Rock (mid N B)→Op SU.Slot)
def allFlat : FC (Dwell (mid N B)):=
  (∑ p:Rock (mid N B),∑ q:Rock (mid N B),cars_P p q 1 (H p q))+
  ∑ b:Bool,∑ p:Rock (mid N B),∑ q:Rock (mid N B),carsSame u0 b p q 1 (F b p q)
/-- Same physical unprojected flat polynomial, both complementary charges
and all mixed coefficients. -/
lemma allFlat_read (hs:∀ b i j,(F b i j)ᵀ= -(F b j i))
    (i j:Rock (mid N B))(a d:SU.Slot):
    portB (allFlat u0 F H) (tag,(i,a)) (tag,(j,d))=F tag i j a d:=by
  classical
  unfold allFlat
  rw [Prism.SameTag.port_add_exact]
  have hm:portB (∑ p:Rock (mid N B),∑ q:Rock (mid N B),cars_P p q 1 (H p q))
      (tag,(i,a)) (tag,(j,d))=0:=by
    simp_rw [roll_P,lineY,gateY,Prism.SameTag.port_finsum,Prism.SameTag.port_linear,
      Prism.SameTag.port_put_pair]
    cases tag <;> simp
  rw [hm,zero_add,Prism.SameTag.port_finsum]
  rw [sum_eq_single tag]
  · exact flatSame_read u0 hu0 tag (F tag) (hs tag) i j a d
  · intro b _ hb
    simp_rw [carsSame,taxiSame_one u0 hu0,lineSame,
      Prism.SameTag.port_finsum,Prism.SameTag.port_linear,Prism.SameTag.port_put_pair]
    cases tag <;> cases b <;> simp_all
  · simp
lemma allFlat_norm (hs:∀ b i j,(F b i j)ᵀ= -(F b j i))
    (i j:Rock (mid N B))(a d:SU.Slot):
    ‖F tag i j a d‖≤‖allFlat u0 F H‖:=by
  rw [←allFlat_read u0 hu0 tag F H hs i j a d,port_eq]
  split
  · simp
  · rw [norm_mul,show ‖parity (tag,(i,a)) {(tag,(j,d))}‖=1 by simp [parity],one_mul]
    exact norm_entry ..
end YM.CF.Oath.SameTag
