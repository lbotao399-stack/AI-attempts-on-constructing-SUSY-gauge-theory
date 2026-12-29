import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Tactic.Ring

/-! Original Functional §3 Eq.(5)-(6): every actual partition
uses a distinguished small mark exactly once. Keep full list of
disjoint label sets, with no extra multiplicative fitted factors. -/
namespace XuGap
open scoped BigOperators
noncomputable section

theorem originalPPartitionMarkUnique944 {ι τ:Type} [DecidableEq ι] [DecidableEq τ]
    (B:Finset τ) (L:τ→Finset ι) (mark:ι)
    (hd:∀ i∈B,∀ j∈B,i≠j→Disjoint (L i) (L j))
    (hm:∃ i∈B,mark∈L i):
    ∃ i∈B,mark∈L i∧∀ j∈B,mark∈L j→j=i:=by
  obtain ⟨i,hi,hm⟩:=hm
  refine ⟨i,hi,hm,?_⟩
  intro j hj hmark
  by_contra hne
  exact (Finset.disjoint_left.mp (hd i hi j hj (Ne.symm hne))) hm hmark

theorem originalPPartitionMarkerCost944 {ι τ:Type} [DecidableEq ι] [DecidableEq τ]
    (B:Finset τ) (L:τ→Finset ι) (mark:ι) (cost:τ→ℝ) (ε:ℝ)
    (hd:∀ i∈B,∀ j∈B,i≠j→Disjoint (L i) (L j))
    (hm:∃ i∈B,mark∈L i):
    (∏ i∈B,if mark∈L i then ε*cost i else cost i)=ε*(∏ i∈B,cost i):=by
  obtain ⟨i,hi,hm,huniq⟩:=originalPPartitionMarkUnique944 B L mark hd hm
  rw [←Finset.mul_prod_erase B (fun j=>if mark∈L j then ε*cost j else cost j) hi,
      ←Finset.mul_prod_erase B cost hi,if_pos hm]
  have he:∏ j∈B.erase i, (if mark∈L j then ε*cost j else cost j)=∏ j∈B.erase i,cost j:=by
    apply Finset.prod_congr rfl
    intro j hj
    have hj':j∈B:=Finset.mem_of_mem_erase hj
    have hn:mark∉L j:=by
      intro h
      exact (Finset.ne_of_mem_erase hj) (huniq j hj' h)
    rw [if_neg hn]
  rw [he]
  ring

theorem originalPPartitionMarkerBound944 {ι τ:Type} [DecidableEq ι] [DecidableEq τ]
    (B:Finset τ) (L:τ→Finset ι) (mark:ι) (cost realCost:τ→ℝ) (ε:ℝ)
    (hcost:∀ i∈B,0≤realCost i)
    (hre:∀ i∈B,realCost i≤if mark∈L i then ε*cost i else cost i)
    (hd:∀ i∈B,∀ j∈B,i≠j→Disjoint (L i) (L j))
    (hm:∃ i∈B,mark∈L i):
    (∏ i∈B,realCost i)≤ε*(∏ i∈B,cost i):=by
  refine (Finset.prod_le_prod hcost hre).trans_eq ?_
  exact originalPPartitionMarkerCost944 B L mark cost ε hd hm

#print axioms originalPPartitionMarkUnique944
#print axioms originalPPartitionMarkerCost944
#print axioms originalPPartitionMarkerBound944
end
end XuGap
