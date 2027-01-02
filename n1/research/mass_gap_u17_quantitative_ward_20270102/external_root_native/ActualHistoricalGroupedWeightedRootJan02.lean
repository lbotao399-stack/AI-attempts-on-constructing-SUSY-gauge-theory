import ActualHistoricalGroupedPriorCapJan02

/-! A grouped coefficientwise HIT-relative-position receiver.
The original measured E norm uses its chosen anchor; original K
filters a hit but also uses its STORED anchor position moment.
Use the separate EAnchor and KHitStoredAnchor receivers for
literal measured caps. This helper applies only after a separate
proved hit-relative metric/placement bound (or coinciding anchor). The complete actual E support and actual old degree
weights are fixed BEFORE the current physical assignment. No
individual q triangle replaces the previous emitted norm. -/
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
variable (P:Config N.val→ActualOldEmittedPhysicalRoleSource432
  (N:=N)(Q:=Q)(E:=E)(K:=K)(Mark:=Mark)(Read:=PriorRead))
variable {SiteKey:Type}[DecidableEq SiteKey]
variable (Bad:Config N.val→Finset SiteKey)
variable (X:Key→Finset SiteKey)(D:K→Finset SiteKey)
variable (oldCap:Key→Finset Mark→Basis→ℝ)
variable (oldCapNonneg:∀e I A,0≤oldCap e I A)
variable (oldCapValid:∀U e I A,actualHistoricalPriorDomainJan02 Bad X D e U→
  actualHistoricalPointGroupedPriceJan02 P U e I A≤oldCap e I A)

/-- Support-hit norm with position relative to the query root.
Do not apply directly to the original measured E or K norm:
E uses its chosen anchor even for selection, K uses hit selection
but its stored anchor for distance. labels are structural. ncover
and far are the literal prior physical support cover and farthest
slot metric, not fresh distances on a different fitted family.
Mark labels are held fixed; true unmarked use I=empty. -/
def actualHistoricalGroupedRootNormJan02
    (cap:Key→Finset Mark→Basis→ℝ)
    (labels:Finset Key)(root:SiteKey)(ncover:Key→ℝ)
    (far:SiteKey→Basis→ℝ)(h:ℝ)(I:Finset Mark):ℝ:=
  ∑e∈labels.filter (fun e=>root∈X e),Real.exp (ncover e)*
    (∑A:Basis,h^A.card*(1+far root A)^2*cap e I A)

theorem actualHistoricalGroupedRootNormMonotoneJan02
    (cap cap':Key→Finset Mark→Basis→ℝ)
    (labels:Finset Key)(root:SiteKey)(ncover:Key→ℝ)
    (far:SiteKey→Basis→ℝ)(h:ℝ)(hh:0≤h)(I:Finset Mark)
    (hle:∀e A,cap e I A≤cap' e I A):
    actualHistoricalGroupedRootNormJan02 X cap labels root ncover far h I≤
    actualHistoricalGroupedRootNormJan02 X cap' labels root ncover far h I:=by
  unfold actualHistoricalGroupedRootNormJan02
  apply Finset.sum_le_sum
  intro e he
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  apply Finset.sum_le_sum
  intro A hA
  exact mul_le_mul_of_nonneg_left (hle e A) (mul_nonneg (pow_nonneg hh _) (sq_nonneg _))

/-- The coefficientwise minimal actual grouped value envelope
inherits the preceding measured anchored bound without changing
any cover/degree weight, one root sum, or adding another E event.
This applies to the true original E prior eta (and separately
to its actual K owner norm), not an assumed new all-depth fit. -/
theorem actualHistoricalMinimalGroupedRootNormLeJan02
    (labels:Finset Key)(root:SiteKey)(ncover:Key→ℝ)
    (far:SiteKey→Basis→ℝ)(h:ℝ)(hh:0≤h)(I:Finset Mark)(eta:ℝ)
    (hOld:actualHistoricalGroupedRootNormJan02 X oldCap labels root ncover far h I≤eta):
    actualHistoricalGroupedRootNormJan02 X
      (actualHistoricalMinimalGroupedCapJan02 P Bad X D)
      labels root ncover far h I≤eta:=by
  apply le_trans _ hOld
  apply actualHistoricalGroupedRootNormMonotoneJan02 X _ _ labels root ncover far h hh I
  intro e A
  exact actualHistoricalMinimalGroupedCapLeJan02 P Bad X D oldCap oldCapNonneg oldCapValid e I A

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualHistoricalMinimalGroupedRootNormLeJan02
