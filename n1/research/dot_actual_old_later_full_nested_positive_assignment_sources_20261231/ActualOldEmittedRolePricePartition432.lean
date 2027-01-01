import ActualOldEmittedPriorRoleBank432

/-! Exact no-double-count physical emitted role price partition.
One original additive connected-log/packing occurrence has
one actual emitted E or K label. Grouping numerical basis
prices by that label changes neither total positive weight
nor actual root assignment. This is not a claim that one
complete merged K is a product of independent owners. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
noncomputable section
variable {Q K:Type}[DecidableEq K]

/-- Partition the genuine ordered source list by its actual
emission labels. Equal labels collect additive occurrences,
not deduplication of the occurrences themselves. -/
theorem actualOldEmittedListPricePartition432
    (keys:List Q)(emit:Q→K)(p:Q→ℝ)(labels:Finset K)
    (h:∀q∈keys,emit q∈labels):
    (∑e∈labels,((keys.filter (fun q=>decide (emit q=e))).map p).sum)=
      (keys.map p).sum:=by
  classical
  induction keys with
  | nil=>simp
  | cons q qs ih=>
    have hq:emit q∈labels:=h q (by simp)
    have hs:∀u∈qs,emit u∈labels:=fun u hu=>h u (by simp [hu])
    have he (e:K):
        (((q::qs).filter (fun u=>decide (emit u=e))).map p).sum=
        (if emit q=e then p q else 0)+
          ((qs.filter (fun u=>decide (emit u=e))).map p).sum:=by
      by_cases hqe:emit q=e <;> simp [hqe]
    simp_rw [he]
    rw [Finset.sum_add_distrib,ih hs]
    have hsingle:(∑e∈labels,if emit q=e then p q else 0)=p q:=by
      rw [Finset.sum_eq_single (emit q)]
      · simp
      · intro e _ he
        simp [Ne.symm he]
      · exact fun hno=>(hno hq).elim
    rw [hsingle]
    rfl

section Physical
variable {N:ℕ+}{E Kflag Mark Read:Type}
  [DecidableEq E][DecidableEq Kflag][Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis" => Finset (SignedSlot (Slot N.val))
variable (P:ActualOldEmittedPhysicalRoleSource432 (N:=N)
  (Q:=Q)(E:=E)(K:=Kflag)(Mark:=Mark)(Read:=Read))

theorem actualOldEmittedRolePricePartition432
    (labels:Finset (E⊕Kflag))
    (h:∀q∈P.keys,P.emission q∈labels)
    (I:Finset Mark)(A:Basis):
    (∑e∈labels,actualOldEmittedRolePrice432 P e I A)=
      (P.keys.map (fun q=>P.price q I A)).sum:=
  actualOldEmittedListPricePartition432 P.keys P.emission (fun q=>P.price q I A) labels h

/-- The same exact equality with the true physical next radius
and external mark count. No duplicate root sum or h charge. -/
theorem actualOldEmittedWeightedRolePricePartition432
    (labels:Finset (E⊕Kflag))
    (h:∀q∈P.keys,P.emission q∈labels)
    (rmark ρ:ℝ):
    (∑I:Finset Mark,rmark^I.card*∑A:Basis,ρ^A.card*
      (∑e∈labels,actualOldEmittedRolePrice432 P e I A))=
    ∑I:Finset Mark,rmark^I.card*∑A:Basis,ρ^A.card*
      (P.keys.map (fun q=>P.price q I A)).sum:=by
  simp_rw [actualOldEmittedRolePricePartition432 P labels h]

end Physical
end
end Step17Source.Occupied.Marked
