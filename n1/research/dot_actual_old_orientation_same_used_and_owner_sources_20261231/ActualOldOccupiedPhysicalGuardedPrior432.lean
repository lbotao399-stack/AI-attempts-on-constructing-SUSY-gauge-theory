import ActualOldOccupiedInheritedGuardedPrior432
import B7ActualOldChronologicalOneUsedPrior432
import ActualOldReverseHeldWeightedAffineOwnerValues432
import ActualOldCurrentUsedColorSaturation432

/-! Actual same old one-Used chart physical incoming E/K guards.
Complete raw support and predicate halo, hard regular-link
roster, remote small-noise complete regular endpoints, and
actual chosen per-copy variant are fixed BEFORE the graph
and current numeric read. Use actual held mean+gZ radius;
one previous emitted E/K source at same raw U. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{I RR E K Optional Mark Q PriorRead:Type}
 [Fintype I][DecidableEq I][Fintype RR][DecidableEq E][DecidableEq K]
 [Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (mult:E→ℕ)
local notation "Copy"=>Σe:E,Fin(mult e)
local notation "Prior"=>ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)(mult:=mult)
local notation "Used"=>A.used

/-- Actual original numbered E/K structural read registries.
These are populated from true previous complete emitted
support and its own output flags, not from numerical nonzero
or a hypothetical current startup K owner. -/
structure ActualOldOccupiedPriorGuardGeometry432 where
  ESupport:Copy→Finset (Site N.val)
  Ehard:Copy→Finset (Link N.val)
  Eint:Copy→Finset (Link N.val)
  remote:Copy→Bool
  variant:Copy→ActualOldOccupiedEVariant432
  valid:∀c,actualOldOccupiedEVariantValid432 (remote c) (variant c)
  KSupport:K→Finset (Site N.val)
  KFlags:K→Finset (Site N.val)
  KFlagsSub:∀k,KFlags k⊆KSupport k
  Khard:K→Finset (Link N.val)
  EhardUsed:∀c e,e∈Ehard c→∀i:I,(A.w.loc i).1=e→i∈Used
  EintUsed:∀c e,e∈Eint c→∀i:I,(A.w.loc i).1=e→i∈Used
  KhardUsed:∀k e,e∈Khard k→∀i:I,(A.w.loc i).1=e→i∈Used

variable (R:ActualOldOccupiedPriorGuardGeometry432 A mult (K:=K))

/-- Whole Gaussian color norm at a true explicit active input
link on the SAME Used coordinates. The EintUsed receipt means
all the required active colors are here, even if a particular
numerical E coefficient does not read them. -/
def actualOldOccupiedUsedNoiseRadius432(z:Used→ℝ)(e:Link N.val):ℝ:=
  Real.sqrt (∑i:Used,if (A.w.loc i.val).1=e then (z i)^2 else 0)

/-- Same literal physical held radius, parameterized by any
actual selected weighted Rows type; no independent numerical
radius or changed coordinate. -/
def actualOldOccupiedHeldPhysicalRadius432(z:Used→ℝ)(e:Link N.val):ℝ:=
  Real.sqrt (∑c:Fin 3,(actualHeldCoordinate A.w A.rows (Real.sqrt A.y)⁻¹
    (actualHeldCompletion Used z A.unused) (e,c))^2)

def actualOldOccupiedHardProduct432(χ:Link N.val→ℝ→ℝ)
    (links:Finset (Link N.val))(z:Used→ℝ):ℝ:=
  ∏e∈links,χ e (actualOldOccupiedHeldPhysicalRadius432 A z e)

def actualOldOccupiedIntProduct432(χ:Link N.val→ℝ→ℝ)
    (links:Finset (Link N.val))(z:Used→ℝ):ℝ:=
  ∏e∈links,χ e (actualOldOccupiedUsedNoiseRadius432 A z e)

/-- Every TRUE original incident face, including good/negative
answers, plus the actual regular numerical protector links.
The previous coefficient's full old reads and remote geometry
queries are retained separately in the original graph record. -/
def actualOldOccupiedEGateRawReads432(c:Copy):Finset (Link N.val):=
  actualOldOccupiedIncomingGoodReads432 (R.ESupport c) ∪ R.Ehard c

def actualOldOccupiedKGateRawReads432(k:K):Finset (Link N.val):=
  actualOldOccupiedIncomingGoodReads432 (R.KSupport k\R.KFlags k) ∪
    actualOldOccupiedIncomingGoodReads432 (R.KFlags k) ∪ R.Khard k

def actualOldOccupiedEGateZReads432(c:Copy):Finset I:=
  Finset.univ.filter fun i=>(A.w.loc i).1∈R.Eint c ∪ R.Ehard c

theorem actualOldOccupiedEGateZReadsUsed432(c:Copy):
    actualOldOccupiedEGateZReads432 A mult R c⊆Used:=by
  intro i hi
  rcases Finset.mem_union.mp (Finset.mem_filter.mp hi).2 with he|he
  · exact R.EintUsed c _ he i rfl
  · exact R.EhardUsed c _ he i rfl

variable (tIn:ℝ)(χhard χint:Link N.val→ℝ→ℝ)
variable (margin:∀c z,R.remote c=true→
    actualOldOccupiedIntProduct432 A χint (R.Eint c) z≠0→
    actualOldOccupiedIncomingGood432 (A.rawNative z) tIn (R.ESupport c)=true ∧
    actualOldOccupiedHardProduct432 A χhard (R.Ehard c) z=1)

def actualOldOccupiedPhysicalGuard432(z:Used→ℝ):
    ActualOldOccupiedPriorGuard432 (E:=E)(K:=K)(mult:=mult) where
  remote:=R.remote
  variant:=R.variant
  valid:=R.valid
  good c:=actualOldOccupiedIncomingGood432 (A.rawNative z) tIn (R.ESupport c)
  hardE c:=actualOldOccupiedHardProduct432 A χhard (R.Ehard c) z
  intE c:=actualOldOccupiedIntProduct432 A χint (R.Eint c) z
  principalMargin c:=margin c z
  outsideK k:=actualOldOccupiedIncomingGood432 (A.rawNative z) tIn (R.KSupport k\R.KFlags k)
  hardK k:=actualOldOccupiedHardProduct432 A χhard (R.Khard k) z

/-- Direct actual previous emitted E/K at SAME raw U with
the original current numbered, selected guards/variant.
No optional numerical callback: current O in Weight once.
Actual P's E formula is the previous true unmasked germ on
good domain and actual K already owns the assigned flags. -/
def actualOldOccupiedPhysicalGuardedPrior432
    (P:Config N.val→ActualOldEmittedPhysicalRoleSource432
      (N:=N)(Q:=Q)(E:=E)(K:=K)(Mark:=Mark)(Read:=PriorRead))
    (z:Used→ℝ):Prior:=
  actualOldOccupiedGuardedPrior432
    (actualOldEmittedNextPriorBank432 (P (A.rawNative z)) mult (fun _=>1))
    (actualOldOccupiedPhysicalGuard432 A mult R tIn χhard χint margin z)

end
end Step17Source.Occupied.Marked