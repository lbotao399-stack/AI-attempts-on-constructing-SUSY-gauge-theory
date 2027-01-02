import ActualHistoricalGroupedPriorCapJan02
import ActualHistoricalPhysicalCoverMetricJan02
import ActualCorrectedFreshShortRadialGermJan02
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Candidate receiver for the original Components section 1 measured regular
physical left-link gauge derivatives, which are independent of external Mark.
P0 is the literal previous regular emitter before its FINAL output flag guard,
with all same original ordered tuple banks and source geometry. No claim that an
arbitrary P0 defines the actual historical continuation, or that a masked
P is differentiable at the good-domain boundary. Native replay pending. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualGeneratedSeedGeometry851
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Dir" => Link N.val→Fin 3→ℝ

/-- Literal original physical left displacement on the stored links.
The direction field is not an exterior/wave provenance Mark. -/
def actualHistoricalPhysicalLeftMoveJan02(U:Config N.val)(d:Dir)(s:ℝ):
    Config N.val:=
  fun e=>actualFrameExpGroup (s • d e)*U e

/-- Ordered iterated left differential in fixed physical directions.
No commuting different left-link derivations or replacing the ordered
product by the exponential of a sum. Analytic existence is separately
supplied for the actual unmasked previous regular formula. -/
def actualHistoricalOrderedLeftJetJan02(F:Config N.val→ℂ):
    List Dir→Config N.val→ℂ
  | [],U=>F U
  | d::ds,U=>deriv (fun s:ℝ=>actualHistoricalOrderedLeftJetJan02 F ds
      (actualHistoricalPhysicalLeftMoveJan02 U d s)) 0

def actualHistoricalPhysicalDirectionAllowedJan02(t:ℝ)(o:Site N.val)(d:Dir):Prop:=
  ∀e:Link N.val,
    Real.sqrt (∑c:Fin 3,(d e c)^2)≤
      t*(1+(XuGap.ActualNativeFaceSelectorBall851.nativeSupDist
           (toNativeSite o) (toNativeSite e.1):ℝ))^2

/-- Exact adjacent same physical t/anchor direction set reentry;
not a scalar-value surrogate for actual derivative bounds. -/
theorem actualHistoricalPhysicalDirectionAdjacentJan02(tprev tnow:ℝ)
    (o:Site N.val)(d:Dir)(ht:tprev=tnow):
    actualHistoricalPhysicalDirectionAllowedJan02 tprev o d↔
      actualHistoricalPhysicalDirectionAllowedJan02 tnow o d:=by rw [ht]

variable {Q E K Mark Read:Type}
  [DecidableEq E][DecidableEq K][Fintype Mark][LinearOrder Mark]
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis" => Finset (SignedSlot (Slot N.val))
local notation "PType" => ActualOldEmittedPhysicalRoleSource432
  (N:=N)(Q:=Q)(E:=E)(K:=K)(Mark:=Mark)(Read:=Read)
variable (P0 P:Config N.val→PType)
variable {SiteKey:Type}[DecidableEq SiteKey]
variable (Bad:Config N.val→Finset SiteKey)
variable (X:E⊕K→Finset SiteKey)(D:K→Finset SiteKey)
variable (anchor:E→Site N.val)

/-- Same literal grouped regular coefficient on its physical good domain.
P0 removes the final predicates from the original regular connected
tuples, but must retain the same q grouping and ordered signed coefficient.
The per-q equality is supplied by actual member supports in X, all D=∅,
and original final output flag guard_value432. -/
theorem actualHistoricalRegularUngroupedReadJan02(U:Config N.val)(e:E)
    (I:Finset Mark)(B:Basis)
    (hkeys:(P0 U).keys=(P U).keys)
    (hemit:(P0 U).emission=(P U).emission)
    (hRaw:∀q∈actualOldEmittedRoleKeys432 (P U) (.inl e),
      (P0 U).raw q I B=(P U).raw q I B):
    actualOldEmittedRoleCoefficient432 (P0 U) (.inl e) I B=
      actualOldEmittedRoleCoefficient432 (P U) (.inl e) I B:=by
  have hf:actualOldEmittedRoleKeys432 (P0 U) (.inl e)=
      actualOldEmittedRoleKeys432 (P U) (.inl e):=by
    unfold actualOldEmittedRoleKeys432
    rw [hkeys,hemit]
  unfold actualOldEmittedRoleCoefficient432
  rw [hf]
  congr 1
  exact List.map_congr_left hRaw

/-- Exact value and all ordered physical derivative orders through six,
differentiating the COMPLETE signed coefficient before absolute value.
It is evaluated on the original good domain using the regular analytic
extension P0; the historical fit supplies its finite upper cap. -/
def actualHistoricalRegularJetValueSetJan02(t:ℝ)(e:E)
    (I:Finset Mark)(B:Basis):Set ℝ:=
  insert 0 {x|∃U:Config N.val,
    actualHistoricalPriorDomainJan02 Bad X D (.inl e) U ∧
      ∃ds:List Dir,ds.length≤6 ∧
      (∀d∈ds,actualHistoricalPhysicalDirectionAllowedJan02 t (anchor e) d) ∧
      x=‖actualHistoricalOrderedLeftJetJan02
        (fun W=>actualOldEmittedRoleCoefficient432 (P0 W) (.inl e) I B) ds U‖}

def actualHistoricalMinimalRegularJetCapJan02(t:ℝ)(e:E)
    (I:Finset Mark)(B:Basis):ℝ:=
  sSup (actualHistoricalRegularJetValueSetJan02 P0 Bad X D anchor t e I B)

variable (t:ℝ)(e:E)(I:Finset Mark)(B:Basis)(C:ℝ)
variable (hC:0≤C)
variable (hJet:∀U:Config N.val,
    actualHistoricalPriorDomainJan02 Bad X D (.inl e) U→
    ∀ds:List Dir,ds.length≤6→
    (∀d∈ds,actualHistoricalPhysicalDirectionAllowedJan02 t (anchor e) d)→
      ‖actualHistoricalOrderedLeftJetJan02
        (fun W=>actualOldEmittedRoleCoefficient432 (P0 W) (.inl e) I B) ds U‖≤C)

theorem actualHistoricalRegularJetValueSetBoundJan02:
    BddAbove (actualHistoricalRegularJetValueSetJan02 P0 Bad X D anchor t e I B):=by
  refine ⟨C,?_⟩
  intro x hx
  rcases Set.mem_insert_iff.mp hx with hx|hx
  · rw [hx]; exact hC
  · obtain ⟨U,hU,ds,hd,hds,rfl⟩:=hx
    exact hJet U hU ds hd hds

theorem actualHistoricalMinimalRegularJetCapLeJan02:
    actualHistoricalMinimalRegularJetCapJan02 P0 Bad X D anchor t e I B≤C:=by
  unfold actualHistoricalMinimalRegularJetCapJan02
  apply csSup_le ⟨0,Set.mem_insert _ _⟩
  intro x hx
  rcases Set.mem_insert_iff.mp hx with hx|hx
  · rw [hx]; exact hC
  · obtain ⟨U,hU,ds,hd,hds,rfl⟩:=hx
    exact hJet U hU ds hd hds

theorem actualHistoricalRegularJetCapValidJan02(U:Config N.val)
    (hU:actualHistoricalPriorDomainJan02 Bad X D (.inl e) U)
    (ds:List Dir)(hd:ds.length≤6)
    (hds:∀d∈ds,actualHistoricalPhysicalDirectionAllowedJan02 t (anchor e) d):
    ‖actualHistoricalOrderedLeftJetJan02
        (fun W=>actualOldEmittedRoleCoefficient432 (P0 W) (.inl e) I B) ds U‖≤
      actualHistoricalMinimalRegularJetCapJan02 P0 Bad X D anchor t e I B:=by
  unfold actualHistoricalMinimalRegularJetCapJan02
  exact le_csSup (actualHistoricalRegularJetValueSetBoundJan02
    P0 Bad X D anchor t e I B C hC hJet)
    (Set.mem_insert_of_mem _ ⟨U,hU,ds,hd,hds,rfl⟩)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualHistoricalRegularUngroupedReadJan02
#print axioms Step17Source.Occupied.Marked.actualHistoricalMinimalRegularJetCapLeJan02
#print axioms Step17Source.Occupied.Marked.actualHistoricalRegularJetCapValidJan02
