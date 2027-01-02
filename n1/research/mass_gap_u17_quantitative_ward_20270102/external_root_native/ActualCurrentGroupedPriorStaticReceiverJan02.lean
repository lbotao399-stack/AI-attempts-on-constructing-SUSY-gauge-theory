import ActualHistoricalGroupedPriorCapJan02
import ActualOldOccupiedInheritedGuardedPrior432

/-! Direct current same-field E/K static score receiver. The
actual historical-native reentry is separately proved; this
module uses the literal current finite incoming Bad predicate,
not arbitrary boolean masks or a fresh numerical prior. -/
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

def actualCurrentPriorBadSetJan02(U:Config N.val)(t:ℝ):Finset (Site N.val):=by
  classical
  exact Finset.univ.filter (fun x=>actualOldIncomingFlagBad432 U t x=true)

theorem actualCurrentPriorGoodNoBadJan02(U:Config N.val)(t:ℝ)(X:Finset (Site N.val))
    (h:actualOldOccupiedIncomingGood432 U t X=true):
    ∀x∈X,x∉actualCurrentPriorBadSetJan02 U t:=by
  classical
  have hg:∀x∈X,actualOldIncomingFlagBad432 U t x=false:=by
    simpa [actualOldOccupiedIncomingGood432] using h
  intro x hx hb
  have htrue:actualOldIncomingFlagBad432 U t x=true:=(Finset.mem_filter.mp hb).2
  rw [hg x hx] at htrue
  contradiction

theorem actualCurrentPriorGoodEmptyBadJan02(U:Config N.val)(t:ℝ)(X:Finset (Site N.val))
    (h:actualOldOccupiedIncomingGood432 U t X=true):
    actualCurrentPriorBadSetJan02 U t∩X=∅:=by
  ext x
  constructor
  · intro hx
    obtain ⟨hb,hx⟩:=Finset.mem_inter.mp hx
    exact (actualCurrentPriorGoodNoBadJan02 U t X h x hx hb).elim
  · intro hx
    simp at hx

variable (P:Config N.val→ActualOldEmittedPhysicalRoleSource432
  (N:=N)(Q:=Q)(E:=E)(K:=K)(Mark:=Mark)(Read:=PriorRead))
variable (X:Key→Finset (Site N.val))(D:K→Finset (Site N.val))(t:ℝ)
local notation "Bad" => fun U=>actualCurrentPriorBadSetJan02 U t
variable (oldCap:Key→Finset Mark→Basis→ℝ)
variable (oldCapNonneg:∀e I A,0≤oldCap e I A)
variable (oldCapValid:∀U e I A,actualHistoricalPriorDomainJan02 Bad X D e U→
  actualHistoricalPointGroupedPriceJan02 P U e I A≤oldCap e I A)

/-- Current master E pointwise guarded positive price: same
actual emitted norm if its literal good/hard guard survives,
else zero. The historical same-domain receipt is precisely
oldCapValid after the original previous/native flag reentry. -/
theorem actualCurrentGuardedGroupedEStaticCapJan02(U:Config N.val)(e:E)
    (I:Finset Mark)(A:Basis)(hard:ℝ):
    (if actualOldOccupiedIncomingGood432 U t (X (.inl e))=true∧hard≠0 then
       min (actualOldEmittedRolePrice432 (P U) (.inl e) I A)
         (actualHistoricalPointGroupedPriceJan02 P U (.inl e) I A) else 0)
    ≤actualHistoricalMinimalGroupedCapJan02 P Bad X D (.inl e) I A:=by
  classical
  split
  · next h=>
    rw [actualHistoricalPointGroupedPriceEffectiveJan02]
    exact actualHistoricalMinimalGroupedCapValidJan02 P Bad X D oldCap oldCapNonneg oldCapValid U _ _ _
      (actualCurrentPriorGoodEmptyBadJan02 U t _ h.1)
  · exact actualHistoricalMinimalGroupedCapNonnegJan02 P Bad X D oldCap oldCapNonneg oldCapValid _ _ _

/-- Current master K guard only sees outside-good and actual
hard profile. The historical original q missing-assigned-flag
zero, which is justified by its true restored owner and prior
same-grid threshold, closes the necessary remaining case. -/
theorem actualCurrentGuardedGroupedKStaticCapJan02(U:Config N.val)(k:K)
    (I:Finset Mark)(A:Basis)(hard:ℝ)(hDX:D k⊆X (.inr k))
    (hQzero:∀d∈D k,d∉Bad U→∀q∈(P U).keys,
      (P U).emission q=.inr k→(P U).raw q I A=0):
    (if actualOldOccupiedIncomingGood432 U t (X (.inr k)\D k)=true∧hard≠0 then
       min (actualOldEmittedRolePrice432 (P U) (.inr k) I A)
         (actualHistoricalPointGroupedPriceJan02 P U (.inr k) I A) else 0)
    ≤actualHistoricalMinimalGroupedCapJan02 P Bad X D (.inr k) I A:=by
  classical
  split
  · next h=>
    rw [actualHistoricalPointGroupedPriceEffectiveJan02]
    exact actualHistoricalGuardedGroupedKCapJan02 P Bad X D oldCap oldCapNonneg oldCapValid U k I A hDX
      (actualCurrentPriorGoodNoBadJan02 U t _ h.1) hQzero
  · exact actualHistoricalMinimalGroupedCapNonnegJan02 P Bad X D oldCap oldCapNonneg oldCapValid _ _ _

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualCurrentGuardedGroupedEStaticCapJan02
#print axioms Step17Source.Occupied.Marked.actualCurrentGuardedGroupedKStaticCapJan02
