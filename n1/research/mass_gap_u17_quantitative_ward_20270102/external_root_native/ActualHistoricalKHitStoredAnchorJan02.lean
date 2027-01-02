import ActualHistoricalEAnchorWeightedRootJan02

/-! Exact original exceptional K hit norm: select by the
requested HIT site z in the actual historical support X,
but keep the farthest-slot weight of its STORED coefficient
anchor o. Do not shift the distance to the hit or spend extra
cover reserve without saying so. Native source candidate. -/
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

/-- Each true K label already includes its assigned D and
actual coefficient anchor, not a newly chosen current owner.
The first argument z is only the root-hit filter. The second
slot moment remains relative to anchor(k). -/
def actualHistoricalKHitStoredAnchorNormJan02
    (cap:Key→Finset Mark→Basis→ℝ)(anchor:K→SiteKey)
    (labels:Finset K)(X:Key→Finset SiteKey)(z:SiteKey)
    (ncover:K→ℝ)(far:SiteKey→Basis→ℝ)(h:ℝ)(I:Finset Mark):ℝ:=
  ∑k∈labels.filter (fun k=>z∈X (.inr k)),Real.exp (ncover k)*
    (∑A:Basis,h^A.card*(1+far (anchor k) A)^2*cap (.inr k) I A)

theorem actualHistoricalKHitStoredAnchorNormMonotoneJan02
    (cap cap':Key→Finset Mark→Basis→ℝ)(anchor:K→SiteKey)
    (labels:Finset K)(X:Key→Finset SiteKey)(z:SiteKey)
    (ncover:K→ℝ)(far:SiteKey→Basis→ℝ)(h:ℝ)(hh:0≤h)(I:Finset Mark)
    (hle:∀k A,cap (.inr k) I A≤cap' (.inr k) I A):
    actualHistoricalKHitStoredAnchorNormJan02 cap anchor labels X z ncover far h I≤
      actualHistoricalKHitStoredAnchorNormJan02 cap' anchor labels X z ncover far h I:=by
  unfold actualHistoricalKHitStoredAnchorNormJan02
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  apply Finset.sum_le_sum
  intro A _
  exact mul_le_mul_of_nonneg_left (hle k A) (mul_nonneg (pow_nonneg hh _) (sq_nonneg _))

variable (P:Config N.val→ActualOldEmittedPhysicalRoleSource432
  (N:=N)(Q:=Q)(E:=E)(K:=K)(Mark:=Mark)(Read:=PriorRead))
variable (Bad:Config N.val→Finset SiteKey)(X:Key→Finset SiteKey)(D:K→Finset SiteKey)
variable (oldCap:Key→Finset Mark→Basis→ℝ)
variable (oldCapNonneg:∀e I A,0≤oldCap e I A)
variable (oldCapValid:∀U e I A,actualHistoricalPriorDomainJan02 Bad X D e U→
  actualHistoricalPointGroupedPriceJan02 P U e I A≤oldCap e I A)

/-- Actual preceding grouped exceptional measured norm
supplied on its genuine assigned domain transfers without
changing any selected owner, anchored position weight, or
counting a second event. No E derivative bound on K. -/
theorem actualHistoricalMinimalGroupedKHitLeJan02
    (anchor:K→SiteKey)(labels:Finset K)(z:SiteKey)(ncover:K→ℝ)
    (far:SiteKey→Basis→ℝ)(h:ℝ)(hh:0≤h)(I:Finset Mark)(etaK:ℝ)
    (hOld:actualHistoricalKHitStoredAnchorNormJan02 oldCap anchor labels X z ncover far h I≤etaK):
    actualHistoricalKHitStoredAnchorNormJan02 (actualHistoricalMinimalGroupedCapJan02 P Bad X D)
      anchor labels X z ncover far h I≤etaK:=by
  apply le_trans _ hOld
  apply actualHistoricalKHitStoredAnchorNormMonotoneJan02 _ _ _ _ _ _ _ _ _ hh _
  intro k A
  exact actualHistoricalMinimalGroupedCapLeJan02 P Bad X D oldCap oldCapNonneg oldCapValid _ _ _

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualHistoricalMinimalGroupedKHitLeJan02
