import ActualHistoricalEAnchorWeightedRootJan02
import ActualOldPreparedShortTwoOpenLift432

/-! Direct identity-background prepared regular E kernel of the
actual previous emitter, with the original signed particle-hole
order and true half-period tie list. No exponentiated E copies or
pre-grouped absolute q terms enter this kernel. Native candidate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
  XuGap.ActualNativeCanonicalLiftPath851
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Q E K Mark PriorRead:Type}
  [DecidableEq E][DecidableEq K][Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis" => Finset (SignedSlot (Slot N.val))
variable (P:Config N.val→ActualOldEmittedPhysicalRoleSource432
  (N:=N)(Q:=Q)(E:=E)(K:=K)(Mark:=Mark)(Read:=PriorRead))
local notation "flat" => (fun (_:Link N.val)=>(1:SU2))

/-- The exact original structural regular emitted labels of
this actual previous P. Group the individual q only through
the original emitter's signed additive coefficient operation. -/
def actualHistoricalPreparedELabelsJan02:Finset E:=
  (((P flat).keys.filterMap fun q=>match (P flat).emission q with
    | .inl e=>some e
    | .inr _=>none)).toFinset

/-- The actual completed regular E log at identity, no new
numerical source. cover is the actual original final connected
cover of that previous label, not its pre-role skeleton.
A changed support/cutoff must be reset in the true cohort before
this prepared bank is formed. -/
def actualHistoricalPreparedRegularIdentityJan02(cover:E→ℕ):
    ActualOldPreparedRegularIdentity432 N.val E where
  labels:=actualHistoricalPreparedELabelsJan02 P
  cover:=cover
  value:=fun e=>actualOldEmittedRoleExterior432 (P flat) (.inl e) ∅

theorem actualHistoricalPreparedRegularIdentityCoeffJan02(cover:E→ℕ)(e:E)(A:Basis):
    actualOutputCoefficient A ((actualHistoricalPreparedRegularIdentityJan02 P cover).value e)=
      actualOldEmittedRoleCoefficient432 (P flat) (.inl e) ∅ A:=
  actualOldEmittedRoleExterior_coeff432 (P flat) (.inl e) ∅ A

/-- Actual ordered opposite-charge Wick slots give one
canonical two-element exterior basis. No slot pair
multiplicity from reordering an exterior product. -/
def actualHistoricalOppositePhysicalBasisJan02(u v:Slot N.val):Basis:=
  {(.inl u:SignedSlot (Slot N.val)),.inr v}

theorem actualHistoricalOppositePhysicalBasisCardJan02(u v:Slot N.val):
    (actualHistoricalOppositePhysicalBasisJan02 u v).card=2:=by
  simp [actualHistoricalOppositePhysicalBasisJan02]

theorem actualHistoricalOppositePhysicalBasisInjectiveJan02:
    Function.Injective (fun p:Slot N.val×Slot N.val=>
      actualHistoricalOppositePhysicalBasisJan02 p.1 p.2):=by
  intro p q he
  have hL:(.inl p.1:SignedSlot (Slot N.val))∈
      actualHistoricalOppositePhysicalBasisJan02 q.1 q.2:=by
    rw [←he]
    simp [actualHistoricalOppositePhysicalBasisJan02]
  have hR:(.inr p.2:SignedSlot (Slot N.val))∈
      actualHistoricalOppositePhysicalBasisJan02 q.1 q.2:=by
    rw [←he]
    simp [actualHistoricalOppositePhysicalBasisJan02]
  apply Prod.ext
  · simpa [actualHistoricalOppositePhysicalBasisJan02] using hL
  · simpa [actualHistoricalOppositePhysicalBasisJan02] using hR

/-- Exact amplitude of the actual ordered old particle-hole
coefficient equals the norm of the original completed grouped
coefficient on its canonical basis; arbitrary q signs have
already cancelled in that grouped coefficient. -/
theorem actualHistoricalPreparedPairNormJan02(cover:E→ℕ)
    (e:E)(u v:Slot N.val):
    ‖actualOldPreparedParticleHoleCoefficient432
      ((actualHistoricalPreparedRegularIdentityJan02 P cover).value e) u v‖=
    actualHistoricalPointGroupedPriceJan02 P flat (.inl e) ∅
      (actualHistoricalOppositePhysicalBasisJan02 u v):=by
  unfold actualOldPreparedParticleHoleCoefficient432
  split <;> simp [actualHistoricalPointGroupedPriceJan02,
    actualHistoricalPreparedRegularIdentityCoeffJan02,actualHistoricalOppositePhysicalBasisJan02]

/-- The actual centered-lift kernel and matrix returned to the
original cancellation theorem, with its literal tie weights,
signed seam and one first-site spatial average. -/
def actualHistoricalPreparedShortCoverKernelJan02(L:ℕ)(cover:E→ℕ)(z:LiftVector):=
  actualOldPreparedShortCoverKernel432 L (actualHistoricalPreparedRegularIdentityJan02 P cover) z

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualHistoricalOppositePhysicalBasisInjectiveJan02
#print axioms Step17Source.Occupied.Marked.actualHistoricalPreparedPairNormJan02
