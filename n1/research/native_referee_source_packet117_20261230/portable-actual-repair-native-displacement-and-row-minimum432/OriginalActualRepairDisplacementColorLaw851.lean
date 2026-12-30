import OriginalActualRepairDisplacementCycle851
import Mathlib.Data.List.ChainOfFn
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! The original actual displacement coloring law on native torus:
independent genuinely ordered cycle words, normalized once and
proper along the actual shift including its last-to-first seam.
No assumption of a uniform proper coloring distribution. -/
namespace XuGap.ActualRepairColorWord851
open scoped BigOperators
noncomputable section

theorem actualProperCyclicFn {q:ℕ}(hq:0<q)(x:Words q)(h:CProper (List.ofFn x))(k:Fin q):
    x k≠x ⟨(k.val+1)%q,Nat.mod_lt _ hq⟩:=by
  let x0:Fin q:=⟨0,hq⟩
  have hc:Proper (List.ofFn x++[x x0]):=by
    obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hq.ne'
    rw [List.ofFn_succ] at h ⊢
    exact h
  have hsn:List.ofFn (Fin.snoc x (x x0))=List.ofFn x++[x x0]:=by
    rw [List.ofFn_succ']
    simp only [Fin.snoc_castSucc,Fin.snoc_last,List.concat_eq_append]
  have hp:Proper (List.ofFn (Fin.snoc x (x x0))):=by rw [hsn];exact hc
  have hchain:=(properChain _).1 hp
  rw [List.isChain_ofFn] at hchain
  have hl:k.val+1<q+1:=Nat.succ_lt_succ k.isLt
  have hh:=hchain k.val hl
  have hfirst:(⟨k.val,Nat.lt_of_succ_lt hl⟩:Fin (q+1))=k.castSucc:=by rfl
  rw [hfirst,Fin.snoc_castSucc] at hh
  by_cases hlt:k.val+1<q
  · let j:Fin q:=⟨k.val+1,hlt⟩
    have hsecond:(⟨k.val+1,hl⟩:Fin (q+1))=j.castSucc:=by rfl
    rw [hsecond,Fin.snoc_castSucc] at hh
    have he:(⟨(k.val+1)%q,Nat.mod_lt _ hq⟩:Fin q)=j:=by apply Fin.ext;exact Nat.mod_eq_of_lt hlt
    rwa [he]
  · have he:k.val+1=q:=by omega
    have hsecond:(⟨k.val+1,hl⟩:Fin (q+1))=Fin.last q:=Fin.ext he
    rw [hsecond,Fin.snoc_last] at hh
    have hzero:(⟨(k.val+1)%q,Nat.mod_lt _ hq⟩:Fin q)=x0:=by
      apply Fin.ext
      simp [he,x0]
    rwa [hzero]

theorem cycLawNonnegative (q:ℕ)(x:Words q):0≤cycLaw q x:=by unfold cycLaw;positivity

theorem actualCyclicMassPositivePeriod (q:ℕ)(hq:2≤q):∑ x:Words q,cycLaw q x=1:=by
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:q≠0)
  exact cycLawMass m (by omega)

end
end XuGap.ActualRepairColorWord851

namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851 ActualRepairColorWord851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

abbrev CycleColors (v:Index):=DisplacementCycle (n:=n) v→Words (cyclePeriod (n:=n) v)

def actualCycleColor (v:Index)(a:CycleColors (n:=n) v)(x:Site n):Color:=
  let p:=(cycleEquiv v).symm x
  a p.1 p.2

def cycleProductLaw (v:Index)(a:CycleColors (n:=n) v):ℝ:=
  ∏ c:DisplacementCycle (n:=n) v,cycLaw (cyclePeriod (n:=n) v) (a c)

theorem actualCycleProductMass (v:Index)(h: nativeDisplacement (n:=n) v≠0):
    ∑ a:CycleColors (n:=n) v,cycleProductLaw v a=1:=by
  unfold cycleProductLaw
  rw [←Fintype.prod_sum]
  simp [actualCyclicMassPositivePeriod _ (cyclePeriodTwo v h)]

theorem actualCycleColorRead (v:Index)(a:CycleColors (n:=n) v)(c:DisplacementCycle (n:=n) v)
    (k:Fin (cyclePeriod (n:=n) v)):actualCycleColor v a (cycleEquiv v (c,k))=a c k:=by
  unfold actualCycleColor
  rw [Equiv.symm_apply_apply]

theorem positiveCycleProduct (v:Index)(a:CycleColors (n:=n) v)(h:0<cycleProductLaw v a)
    (c:DisplacementCycle (n:=n) v):0<cycLaw (cyclePeriod (n:=n) v) (a c):=by
  by_contra! hn
  have he:cycLaw (cyclePeriod (n:=n) v) (a c)=0:=le_antisymm hn (cycLawNonnegative _ _)
  have hz:cycleProductLaw v a=0:=by
    unfold cycleProductLaw
    exact Finset.prod_eq_zero (Finset.mem_univ c) he
  rw [hz] at h
  exact (lt_irrefl _ h)

theorem actualPhysicalProperShift (v:Index)(a:CycleColors (n:=n) v)(h:0<cycleProductLaw v a)
    (x:Site n):actualCycleColor v a x≠actualCycleColor v a (torusShift x v):=by
  let p:=(cycleEquiv v).symm x
  have hx:cycleEquiv v p=x:=(cycleEquiv v).apply_symm_apply x
  rw [←hx,←actualCycleNext v p.1 p.2,actualCycleColorRead,actualCycleColorRead]
  have hp:=positiveCycleProduct v a h p.1
  have hc:=positiveCyclicLawProper _ _ hp
  exact actualProperCyclicFn (cyclePeriodPositive v) (a p.1) hc p.2

end
end XuGap.ActualRepairInstructionOrbit851
#print axioms XuGap.ActualRepairColorWord851.actualProperCyclicFn
#print axioms XuGap.ActualRepairInstructionOrbit851.actualCycleProductMass
#print axioms XuGap.ActualRepairInstructionOrbit851.actualPhysicalProperShift
