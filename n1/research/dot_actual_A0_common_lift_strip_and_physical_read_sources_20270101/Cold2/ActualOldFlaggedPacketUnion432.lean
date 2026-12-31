import ActualOldFlaggedPacketStrengthReserve432

/-! Original true flagged coarse-face magnitude: union of physical
tested packets at SAME actual output. This is the exact inequality
needed before multiplying original connected exterior activities.
The output-only halo is not a newly tested packet. -/
namespace XuGap.ActualOwnerAllFlaggedMagnitude851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
open scoped BigOperators
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C]
  {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

theorem actualFlaggedMagnitude_fullIndicator432 (A:Finset C):
    flaggedMagnitude X A=∑q:C,if q∈flaggedOutputSet X A then chord (X.coarseGroup q) else 0:=by
  classical
  rw [←Finset.sum_filter]
  simp [flaggedMagnitude]

theorem actualFlaggedMagnitude_union432 (A B0:Finset C):
    flaggedMagnitude X (A∪B0)≤flaggedMagnitude X A+flaggedMagnitude X B0:=by
  classical
  rw [actualFlaggedMagnitude_fullIndicator432,actualFlaggedMagnitude_fullIndicator432,
    actualFlaggedMagnitude_fullIndicator432,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q _
  unfold flaggedOutputSet
  simp only [Finset.mem_filter,Finset.mem_union]
  by_cases hA:q∈A <;> by_cases hB:q∈B0 <;>
    by_cases hc:X.tc<chord (X.coarseGroup q) <;>
    simp only [hA,hB,hc,true_or,false_or,or_false,or_true,true_and,false_and,and_true,
      and_false,ite_true,ite_false,add_zero,zero_add] <;>
    have hnn:0≤chord (X.coarseGroup q):=Real.sqrt_nonneg _
    <;> linarith

/-- Actual packet list retains every occurrence, including repeated
packet labels; the final physical union counts each stored face once. -/
def actualFlaggedPacketUnion432 (As:List (Finset C)):Finset C:=
  As.foldr (·∪·) ∅

theorem actualFlaggedMagnitude_listUnion432 (As:List (Finset C)):
    flaggedMagnitude X (actualFlaggedPacketUnion432 As)≤(As.map (flaggedMagnitude X)).sum:=by
  induction As with
  | nil=>simp [actualFlaggedPacketUnion432,flaggedMagnitude,flaggedOutputSet]
  | cons A As ih=>
    change flaggedMagnitude X (A∪actualFlaggedPacketUnion432 As)≤
      flaggedMagnitude X A+(As.map (flaggedMagnitude X)).sum
    exact (actualFlaggedMagnitude_union432 X A _).trans (add_le_add_left ih _)

end
end XuGap.ActualOwnerAllFlaggedMagnitude851
