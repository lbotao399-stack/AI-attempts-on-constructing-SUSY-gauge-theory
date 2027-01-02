import ActualHistoricalGroupedWeightedRootJan02

/-! Original regular E chosen-anchor norm, distinct from the
exceptional K assigned-support hit norm. Components §1/119.5
explicitly uses each prior E label's actual chosen o in X.
No hidden second root sum. Native source candidate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Q E K Mark PriorRead:Type}
  [DecidableEq E][DecidableEq K][Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis" => Finset (SignedSlot (Slot N.val))
local notation "Key" => E⊕K
variable {SiteKey:Type}[DecidableEq SiteKey]

/-- Value/derivative coefficientwise price is already the
preceding actual measured grouped E cap. This definition only
collects its true old anchor and norm weights. -/
def actualHistoricalEWeightedPriorAtJan02
    (cap:Key→Finset Mark→Basis→ℝ)(anchor:E→SiteKey)
    (ncover:E→ℝ)(far:SiteKey→Basis→ℝ)(h:ℝ)(I:Finset Mark)(e:E):ℝ:=
  Real.exp (ncover e)*∑A:Basis,h^A.card*(1+far (anchor e) A)^2*cap (.inl e) I A

/-- One exact structural chosen anchor per E label. No
selection by numerical nonzero, no support-membership hit
substituted for the original chosen-anchor measurement. -/
def actualHistoricalEAnchorNormJan02
    (cap:Key→Finset Mark→Basis→ℝ)(anchor:E→SiteKey)
    (labels:Finset E)(root:SiteKey)(ncover:E→ℝ)
    (far:SiteKey→Basis→ℝ)(h:ℝ)(I:Finset Mark):ℝ:=
  ∑e∈labels.filter (fun e=>anchor e=root),
    actualHistoricalEWeightedPriorAtJan02 cap anchor ncover far h I e

theorem actualHistoricalEAnchorNormMonotoneJan02
    (cap cap':Key→Finset Mark→Basis→ℝ)(anchor:E→SiteKey)
    (labels:Finset E)(root:SiteKey)(ncover:E→ℝ)
    (far:SiteKey→Basis→ℝ)(h:ℝ)(hh:0≤h)(I:Finset Mark)
    (hle:∀e A,cap (.inl e) I A≤cap' (.inl e) I A):
    actualHistoricalEAnchorNormJan02 cap anchor labels root ncover far h I≤
    actualHistoricalEAnchorNormJan02 cap' anchor labels root ncover far h I:=by
  unfold actualHistoricalEAnchorNormJan02 actualHistoricalEWeightedPriorAtJan02
  apply Finset.sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  apply Finset.sum_le_sum
  intro A _
  exact mul_le_mul_of_nonneg_left (hle e A) (mul_nonneg (pow_nonneg hh _) (sq_nonneg _))

section Grouped
variable (P:Config N.val→ActualOldEmittedPhysicalRoleSource432
  (N:=N)(Q:=Q)(E:=E)(K:=K)(Mark:=Mark)(Read:=PriorRead))
variable (Bad:Config N.val→Finset SiteKey)(X:Key→Finset SiteKey)(D:K→Finset SiteKey)
variable (oldCap:Key→Finset Mark→Basis→ℝ)
variable (oldCapNonneg:∀e I A,0≤oldCap e I A)
variable (oldCapValid:∀U e I A,actualHistoricalPriorDomainJan02 Bad X D e U→
  actualHistoricalPointGroupedPriceJan02 P U e I A≤oldCap e I A)

theorem actualHistoricalMinimalGroupedEAnchorLeJan02
    (anchor:E→SiteKey)(labels:Finset E)(root:SiteKey)(ncover:E→ℝ)
    (far:SiteKey→Basis→ℝ)(h:ℝ)(hh:0≤h)(I:Finset Mark)(eta:ℝ)
    (hOld:actualHistoricalEAnchorNormJan02 oldCap anchor labels root ncover far h I≤eta):
    actualHistoricalEAnchorNormJan02
      (actualHistoricalMinimalGroupedCapJan02 P Bad X D)
      anchor labels root ncover far h I≤eta:=by
  apply le_trans _ hOld
  apply actualHistoricalEAnchorNormMonotoneJan02 _ _ _ _ _ _ _ _ hh _
  intro e A
  exact actualHistoricalMinimalGroupedCapLeJan02 P Bad X D oldCap oldCapNonneg oldCapValid _ _ _

end Grouped

section AnchorSum
variable [Fintype SiteKey]
variable (cap:Key→Finset Mark→Basis→ℝ)(anchor:E→SiteKey)
variable (labels:Finset E)(ncover:E→ℝ)
variable (far:SiteKey→Basis→ℝ)(h:ℝ)(I:Finset Mark)
local notation "w" e=>actualHistoricalEWeightedPriorAtJan02 cap anchor ncover far h I e
local notation "aNorm" r=>actualHistoricalEAnchorNormJan02 cap anchor labels r ncover far h I

/-- Exact finite accounting for each old chosen anchor. The
normalizing cardinal cancels in the flat translation average;
a label with a large support is NOT counted at every site. -/
theorem actualHistoricalEAnchorTotalJan02:
    (∑e∈labels,w e)=∑r:SiteKey,aNorm r:=by
  classical
  unfold actualHistoricalEAnchorNormJan02
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  symm
  rw [Finset.sum_eq_single (anchor e)]
  · simp
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

theorem actualHistoricalEAnchorTotalBoundJan02(eta:ℝ)
    (hEta:∀r:SiteKey,aNorm r≤eta):
    (∑e∈labels,w e)≤(Fintype.card SiteKey:ℝ)*eta:=by
  rw [actualHistoricalEAnchorTotalJan02 cap anchor labels ncover far h I]
  calc
    _≤∑_r:SiteKey,eta:=Finset.sum_le_sum (fun r _=>hEta r)
    _=_:=by simp

/-- Anchor placement weight may depend on the old anchor
only. This exact partition is used in the true spare-cover
conversion of E anchor bound to a fixed hit, not by assuming
the previous measured norm already pays all hits. -/
theorem actualHistoricalEWeightedAnchorTotalJan02(weight:SiteKey→ℝ):
    (∑e∈labels,weight (anchor e)*w e)=∑r:SiteKey,weight r*aNorm r:=by
  classical
  unfold actualHistoricalEAnchorNormJan02
  simp_rw [Finset.mul_sum,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  symm
  rw [Finset.sum_eq_single (anchor e)]
  · simp
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

theorem actualHistoricalEWeightedAnchorTotalBoundJan02(weight:SiteKey→ℝ)(eta:ℝ)
    (hw:∀r,0≤weight r)(hEta:∀r:SiteKey,aNorm r≤eta):
    (∑e∈labels,weight (anchor e)*w e)≤eta*∑r:SiteKey,weight r:=by
  rw [actualHistoricalEWeightedAnchorTotalJan02 cap anchor labels ncover far h I weight]
  calc
    _≤∑r:SiteKey,weight r*eta:=Finset.sum_le_sum
      (fun r _=>mul_le_mul_of_nonneg_left (hEta r) (hw r))
    _=_:=by rw [Finset.mul_sum];simp_rw [mul_comm eta]

end AnchorSum
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualHistoricalMinimalGroupedEAnchorLeJan02
#print axioms Step17Source.Occupied.Marked.actualHistoricalEAnchorTotalBoundJan02
#print axioms Step17Source.Occupied.Marked.actualHistoricalEWeightedAnchorTotalBoundJan02
