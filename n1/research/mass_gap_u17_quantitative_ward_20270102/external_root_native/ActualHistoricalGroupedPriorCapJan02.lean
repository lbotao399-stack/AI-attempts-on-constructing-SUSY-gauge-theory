import ActualHistoricalRestoredQFlagJan02
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! Use the literal completed grouped coefficient of the previous
emitter on its own actual domain. No sum of absolute historical q
terms stands in for the prior fitted norm. Native source candidate. -/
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

/-- Actual already completed grouped coefficient norm at the
current physical raw field, after historical cancellation. It
is a valid pointwise grouped price on all fields, independently
of which domain has the previous small fitted coefficient cap. -/
def actualHistoricalPointGroupedPriceJan02(U:Config N.val)(e:Key)
    (I:Finset Mark)(A:Basis):ℝ:=
  ‖actualOldEmittedRoleCoefficient432 (P U) e I A‖

theorem actualHistoricalPointGroupedPriceEffectiveJan02
    (U:Config N.val)(e:Key)(I:Finset Mark)(A:Basis):
    min (actualOldEmittedRolePrice432 (P U) e I A)
      (actualHistoricalPointGroupedPriceJan02 P U e I A)=
    actualHistoricalPointGroupedPriceJan02 P U e I A:=
  min_eq_right (actualOldEmittedRoleCoefficient_price432 (P U) e I A)

variable {SiteKey:Type}[DecidableEq SiteKey]
variable (Bad:Config N.val→Finset SiteKey)
variable (X:Key→Finset SiteKey)(D:K→Finset SiteKey)

/-- Historical regular domain and genuine assigned flagged domain.
Use the SAME actual previous output/current input Bad and true
previous physical overlap X. Final predicate-only halo is not X. -/
def actualHistoricalPriorDomainJan02(e:Key)(U:Config N.val):Prop:=
  match e with
  | .inl _=>Bad U∩X e=∅
  | .inr k=>Bad U∩X e=D k

variable (oldCap:Key→Finset Mark→Basis→ℝ)
variable (oldCapNonneg:∀e I A,0≤oldCap e I A)
variable (oldCapValid:∀U e I A,actualHistoricalPriorDomainJan02 Bad X D e U→
  actualHistoricalPointGroupedPriceJan02 P U e I A≤oldCap e I A)

/-- Minimal value cap from the actual previous grouped coefficient
on its correct domain. Include 0 so an empty domain does not create
a spurious exception. The true previous coefficientwise envelope
dominates it; this is NOT a new inductive fit assumption. -/
def actualHistoricalGroupedValueSetJan02(e:Key)(I:Finset Mark)(A:Basis):Set ℝ:=
  insert 0 {x|∃U,actualHistoricalPriorDomainJan02 Bad X D e U ∧
    x=actualHistoricalPointGroupedPriceJan02 P U e I A}

def actualHistoricalMinimalGroupedCapJan02(e:Key)(I:Finset Mark)(A:Basis):ℝ:=
  sSup (actualHistoricalGroupedValueSetJan02 P Bad X D e I A)

theorem actualHistoricalGroupedValueSetBoundJan02(e:Key)(I:Finset Mark)(A:Basis):
    BddAbove (actualHistoricalGroupedValueSetJan02 P Bad X D e I A):=by
  refine ⟨oldCap e I A,?_⟩
  intro x hx
  rcases Set.mem_insert_iff.mp hx with he|he
  · rw [he];exact oldCapNonneg e I A
  · obtain ⟨U,hU,rfl⟩:=he
    exact oldCapValid U e I A hU

theorem actualHistoricalMinimalGroupedCapLeJan02(e:Key)(I:Finset Mark)(A:Basis):
    actualHistoricalMinimalGroupedCapJan02 P Bad X D e I A≤oldCap e I A:=by
  unfold actualHistoricalMinimalGroupedCapJan02
  apply csSup_le ⟨0,Set.mem_insert _ _⟩
  intro x hx
  rcases Set.mem_insert_iff.mp hx with he|he
  · rw [he];exact oldCapNonneg e I A
  · obtain ⟨U,hU,rfl⟩:=he
    exact oldCapValid U e I A hU

theorem actualHistoricalMinimalGroupedCapNonnegJan02(e:Key)(I:Finset Mark)(A:Basis):
    0≤actualHistoricalMinimalGroupedCapJan02 P Bad X D e I A:=by
  unfold actualHistoricalMinimalGroupedCapJan02
  exact le_csSup (actualHistoricalGroupedValueSetBoundJan02 P Bad X D oldCap oldCapNonneg oldCapValid e I A)
    (Set.mem_insert _ _)

theorem actualHistoricalMinimalGroupedCapValidJan02(U:Config N.val)(e:Key)(I:Finset Mark)(A:Basis)
    (hU:actualHistoricalPriorDomainJan02 Bad X D e U):
    actualHistoricalPointGroupedPriceJan02 P U e I A≤
      actualHistoricalMinimalGroupedCapJan02 P Bad X D e I A:=by
  unfold actualHistoricalMinimalGroupedCapJan02
  exact le_csSup (actualHistoricalGroupedValueSetBoundJan02 P Bad X D oldCap oldCapNonneg oldCapValid e I A)
    (Set.mem_insert_of_mem _ ⟨U,hU,rfl⟩)

/-- Same exact grouped K coefficient under the current outside-good
guard. A missing assigned flag is paid by the ACTUAL previous q
zero identity from the true emitted syntax, not an assumption that
the current hard profile itself implies flags. -/
theorem actualHistoricalGuardedGroupedKCapJan02(U:Config N.val)(k:K)
    (I:Finset Mark)(A:Basis)(hDX:D k⊆X (.inr k))
    (hout:∀d∈X (.inr k)\D k,d∉Bad U)
    (hQzero:∀d∈D k,d∉Bad U→∀q∈(P U).keys,
      (P U).emission q=.inr k→(P U).raw q I A=0):
    actualHistoricalPointGroupedPriceJan02 P U (.inr k) I A≤
      actualHistoricalMinimalGroupedCapJan02 P Bad X D (.inr k) I A:=by
  apply actualGroupedFlaggedPriceOnOutsideGoodJan02 (Bad U) (X (.inr k)) (D k)
    (actualOldEmittedRoleCoefficient432 (P U) (.inr k) I A)
  · exact actualHistoricalMinimalGroupedCapNonnegJan02 P Bad X D oldCap oldCapNonneg oldCapValid _ _ _
  · exact hDX
  · exact hout
  · intro hvalid
    exact actualHistoricalMinimalGroupedCapValidJan02 P Bad X D oldCap oldCapNonneg oldCapValid U _ _ _ hvalid
  · intro d hd hmiss
    exact actualOldGroupedKZeroJan02 (P U) k I A (hQzero d hd hmiss)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualHistoricalMinimalGroupedCapLeJan02
#print axioms Step17Source.Occupied.Marked.actualHistoricalGuardedGroupedKCapJan02
