import B7ActualOldRestoredTargetSupportAddress432
import B7ActualOldTargetFiberPrice432
import YM.CF.Scree.Brief

/-! The genuine numbered output label fiber aggregation into
actual target Hub and Force addresses. Exact target support
currency and anchor/hit predicates. This is a positive
coefficient-price aggregation only; actual numerical F/K
must separately be the same emitted coefficient sum on
these fibers, not inferred from the price. Source-only. -/
namespace Step17Source.Occupied.Marked
open YM YM.CF YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped BigOperators
noncomputable section
variable (n:YM.Lattice.Side){L:Type*}[Fintype L]
variable (p:YM.RG.BudgetPoint)(price:L→ℝ)

theorem actualOldTargetHubFiberMassRoot432(addr:L→Hub n)(x:Seat n):
    (∑a:Hub n,if x=a.val.1 then p.mass a.val.2
        (actualOldTargetFiberPrice432 addr price a) else 0)=
      ∑l:L,if x=(addr l).val.1 then p.mass (addr l).val.2 (price l) else 0:=by
  classical
  let weight:=fun a:Hub n=>if x=a.val.1 then p.mass a.val.2 1 else 0
  have h:=actualOldTargetFiberPriceSum432 addr price weight
  unfold weight at h
  simp_rw [YM.RG.BudgetPoint.mass,mul_one,ite_mul,zero_mul] at h
  exact h

theorem actualOldTargetForceFiberMassHit432(addr:L→Force n)(x:Seat n):
    (∑a:Force n,if x∈a.val.1.val.2 then p.mass a.val.1.val.2
        (actualOldTargetFiberPrice432 addr price a) else 0)=
      ∑l:L,if x∈(addr l).val.1.val.2 then p.mass (addr l).val.1.val.2 (price l) else 0:=by
  classical
  let weight:=fun a:Force n=>if x∈a.val.1.val.2 then p.mass a.val.1.val.2 1 else 0
  have h:=actualOldTargetFiberPriceSum432 addr price weight
  unfold weight at h
  simp_rw [YM.RG.BudgetPoint.mass,mul_one,ite_mul,zero_mul] at h
  exact h

theorem actualOldTargetHubFiberIncWeight432(addr:L→Hub n)(δ:ℝ)
    (hp:∀l,0≤price l)
    (hroot:∀x:Seat n,
      (∑l:L,if x=(addr l).val.1 then p.mass (addr l).val.2 (price l) else 0)≤δ):
    ∃ v:Hub n→ℝ,(∀a,0≤v a)∧
      ∀x:Seat n,(∑a:Hub n,if x=a.val.1 then p.mass a.val.2 (v a) else 0)≤δ:=by
  refine ⟨actualOldTargetFiberPrice432 addr price,actualOldTargetFiberPriceNonnegative432 addr price hp,?_⟩
  intro x
  rw [actualOldTargetHubFiberMassRoot432 n p price addr x]
  exact hroot x

theorem actualOldTargetForceFiberDarkWeight432(addr:L→Force n)(δ:ℝ)
    (hp:∀l,0≤price l)
    (hhit:∀x:Seat n,
      (∑l:L,if x∈(addr l).val.1.val.2 then p.mass (addr l).val.1.val.2 (price l) else 0)≤δ):
    ∃ v:Force n→ℝ,(∀a,0≤v a)∧
      ∀x:Seat n,(∑a:Force n,if x∈a.val.1.val.2 then p.mass a.val.1.val.2 (v a) else 0)≤δ:=by
  refine ⟨actualOldTargetFiberPrice432 addr price,actualOldTargetFiberPriceNonnegative432 addr price hp,?_⟩
  intro x
  rw [actualOldTargetForceFiberMassHit432 n p price addr x]
  exact hhit x

end
end Step17Source.Occupied.Marked
