import OriginalActualRepairFiniteRecordDistinct851
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! True original displacement coloring cycles on the actual finite
torus. The translation by a nonzero bounded lifted displacement
has a genuine finite period >=2; actual torus sites reindex into
coset cycles and ordered Fin period positions, including the seam. -/
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851
noncomputable section
variable {n:ℕ}[NeZero n]

def nativeDisplacement (v:Index):Site n:=fun i=>(v i:ZMod n)

theorem nativeDisplacementNeZero (v:Index)(R:ℕ)(hv:v≠0)
    (hR:∀i,|v i|≤(R:ℤ))(hn:2*R<n):nativeDisplacement (n:=n) v≠0:=by
  intro h
  apply hv
  funext i
  have hi:=congrFun h i
  change (v i:ZMod n)=0 at hi
  obtain ⟨k,hk⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd (v i) n).mp hi
  by_cases he:k=0
  · simp [he] at hk
    exact hk
  · have hnz:(0:ℤ)<(n:ℤ):=by exact_mod_cast Nat.zero_lt_of_ne_zero (NeZero.ne n)
    have hkpos : 0 < |k| := abs_pos.mpr he
    have hka:1≤|k|:=by omega
    have hh:n≤|(n:ℤ)*k|:=by rw [abs_mul,abs_of_nonneg hnz.le];nlinarith
    rw [←hk] at hh
    have hri:=hR i
    omega

def cyclePeriod (v:Index):ℕ:=addOrderOf (nativeDisplacement (n:=n) v)

abbrev DisplacementCycle (v:Index):Type:=Site n ⧸ AddSubgroup.zmultiples (nativeDisplacement (n:=n) v)

instance (v:Index):Fintype (DisplacementCycle (n:=n) v):=Fintype.ofFinite _

theorem cyclePeriodPositive (v:Index):0<cyclePeriod (n:=n) v:=addOrderOf_pos _
theorem cyclePeriodTwo (v:Index)(h:nativeDisplacement (n:=n) v≠0):2≤cyclePeriod (n:=n) v:=by
  have hp:=cyclePeriodPositive (n:=n) v
  have h1:cyclePeriod (n:=n) v≠1:=fun hEq=>h (AddMonoid.addOrderOf_eq_one_iff.mp hEq)
  omega

def cycleIndexRead (v:Index)(p:DisplacementCycle (n:=n) v×Fin (cyclePeriod (n:=n) v)):Site n:=
  p.1.out+p.2.val•nativeDisplacement v

omit [NeZero n] in theorem cycleQuotientRead (v:Index)(p:DisplacementCycle (n:=n) v×Fin (cyclePeriod (n:=n) v)):
    (cycleIndexRead v p:DisplacementCycle (n:=n) v)=p.1:=by
  unfold cycleIndexRead
  rw [QuotientAddGroup.mk_add]
  have h:((p.2.val•nativeDisplacement (n:=n) v:Site n):DisplacementCycle (n:=n) v)=0:=by
    apply (QuotientAddGroup.eq_zero_iff _).2
    exact AddSubgroup.nsmul_mem_zmultiples _ _
  rw [h,add_zero]
  exact Quotient.out_eq' p.1

theorem cycleIndexBijective (v:Index):Function.Bijective (cycleIndexRead (n:=n) v):=by
  let a:=nativeDisplacement (n:=n) v
  let E:=finEquivZMultiples (isOfFinAddOrder_of_finite a)
  constructor
  · intro p q hpq
    have hc:p.1=q.1:=(cycleQuotientRead v p).symm.trans ((congrArg (fun x:Site n=>(x:DisplacementCycle (n:=n) v)) hpq).trans (cycleQuotientRead v q))
    apply Prod.ext hc
    have he:p.2.val•a=q.2.val•a:=by
      change p.1.out+p.2.val•a=q.1.out+q.2.val•a at hpq
      rw [hc] at hpq
      exact add_left_cancel hpq
    apply E.injective
    apply Subtype.ext
    exact he
  · intro x
    let c:DisplacementCycle (n:=n) v:=(x:DisplacementCycle (n:=n) v)
    have hq:((x-c.out:Site n):DisplacementCycle (n:=n) v)=0:=by
      have hout:(c.out:DisplacementCycle (n:=n) v)=c:=Quotient.out_eq' c
      rw [QuotientAddGroup.mk_sub,hout]
      change c-c=0
      exact sub_self c
    have hm:x-c.out∈AddSubgroup.zmultiples a:=(QuotientAddGroup.eq_zero_iff _).1 hq
    let k:=E.symm ⟨x-c.out,hm⟩
    refine ⟨(c,k),?_⟩
    have he:=congrArg Subtype.val (E.apply_symm_apply ⟨x-c.out,hm⟩)
    change k.val•a=x-c.out at he
    change c.out+k.val•a=x
    rw [he]
    abel

def cycleEquiv (v:Index):
    (DisplacementCycle (n:=n) v×Fin (cyclePeriod (n:=n) v))≃Site n:=
  Equiv.ofBijective (cycleIndexRead v) (cycleIndexBijective v)

theorem actualCycleRead (v:Index)(c:DisplacementCycle (n:=n) v)(k:Fin (cyclePeriod (n:=n) v)):
    cycleEquiv v (c,k)=c.out+k.val•nativeDisplacement v:=by
  rfl

def cycleNext (v:Index)(k:Fin (cyclePeriod (n:=n) v)):Fin (cyclePeriod (n:=n) v):=
  ⟨(k.val+1)%cyclePeriod (n:=n) v,Nat.mod_lt _ (cyclePeriodPositive v)⟩

theorem actualCycleNext (v:Index)(c:DisplacementCycle (n:=n) v)(k:Fin (cyclePeriod (n:=n) v)):
    cycleEquiv v (c,cycleNext v k)=torusShift (cycleEquiv v (c,k)) v:=by
  rw [actualCycleRead,actualCycleRead]
  change c.out+((k.val+1)%addOrderOf (nativeDisplacement (n:=n) v))•nativeDisplacement v=
    c.out+k.val•nativeDisplacement v+nativeDisplacement v
  have hm: addOrderOf (nativeDisplacement (n:=n) v)•nativeDisplacement (n:=n) v=0:=by
    rw [←addOrderOf_dvd_iff_nsmul_eq_zero]
  by_cases h:k.val+1<addOrderOf (nativeDisplacement (n:=n) v)
  · rw [Nat.mod_eq_of_lt h,succ_nsmul,add_assoc]
  · have he:k.val+1=addOrderOf (nativeDisplacement (n:=n) v):=by
      have hh:k.val<addOrderOf (nativeDisplacement (n:=n) v):=k.isLt
      omega
    rw [he,Nat.mod_self,zero_nsmul,add_zero,add_assoc,←succ_nsmul,he,hm,add_zero]

end
end XuGap.ActualRepairInstructionOrbit851
#print axioms XuGap.ActualRepairInstructionOrbit851.nativeDisplacementNeZero
#print axioms XuGap.ActualRepairInstructionOrbit851.cyclePeriodTwo
#print axioms XuGap.ActualRepairInstructionOrbit851.actualCycleRead
#print axioms XuGap.ActualRepairInstructionOrbit851.actualCycleNext
