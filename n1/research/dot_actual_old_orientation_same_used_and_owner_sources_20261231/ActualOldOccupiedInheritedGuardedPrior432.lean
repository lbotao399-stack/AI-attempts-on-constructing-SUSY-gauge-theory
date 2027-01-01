import ActualOldCurrentOptionalUnitPrior432
import ActualOldIncomingRawFlagBadMeasurable432

/-! Original occupied Components §3 / startup (1). Incoming E
has the POSITIVE exterior exponent sign. Expand its actual
factorial first; split each numbered occurrence LINEARLY.
The primary scalar exp(-E)-1 is NOT a per-copy occupied
E factor. True raw scalar is good indicator times hard
protector; remote principal is int profile times same hard
protector on the true smooth germ. Companion raw−principal.
Original true numbered key/factorial, support and mask
unchanged. Incoming K owns its own assigned flag predicate;
outside-good and hard protector multiply once. Source only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open Step17Source.Occupied.HardTwo
open OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{E K Optional Mark:Type}{mult:E→ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [Fintype Mark][LinearOrder Mark]
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Prior"=>ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)(mult:=mult)
local notation "Copy"=>Σe:E,Fin(mult e)
local notation "Ext"=>OldInheritedExt432 N.val

inductive ActualOldOccupiedEVariant432
  | raw | principal | companion
  deriving DecidableEq

def actualOldOccupiedEVariantValid432(remote:Bool):ActualOldOccupiedEVariant432→Prop
  | .raw=>remote=false
  | .principal=>remote=true
  | .companion=>remote=true

/-- Scalar raw and principal values on the SAME actual held
chart. The unmasked germ is needed only when the indicated
factor is nonzero; guard/read records remain when zero. -/
def actualOldOccupiedERaw432(good:Bool)(hard:ℝ)(F:Ext):Ext:=
  if good=true ∧ hard≠0 then (hard:ℂ) • F else 0

def actualOldOccupiedEPrincipal432(int hard:ℝ)(F:Ext):Ext:=
  if int=0 then 0 else ((int*hard:ℝ):ℂ) • F

def actualOldOccupiedESelected432(v:ActualOldOccupiedEVariant432)
    (good:Bool)(hard int:ℝ)(F:Ext):Ext:=
  match v with
  | .raw=>actualOldOccupiedERaw432 good hard F
  | .principal=>actualOldOccupiedEPrincipal432 int hard F
  | .companion=>actualOldOccupiedERaw432 good hard F-
      actualOldOccupiedEPrincipal432 int hard F

theorem actualOldOccupiedERemoteSplit432(good:Bool)(hard int:ℝ)(F:Ext):
    actualOldOccupiedESelected432 .principal good hard int F+
      actualOldOccupiedESelected432 .companion good hard int F=
      actualOldOccupiedERaw432 good hard F:=by
  simp [actualOldOccupiedESelected432]
  abel

theorem actualOldOccupiedECompanionPlateau432(good:Bool)(hard int:ℝ)(F:Ext)
    (hg:good=true)(hh:hard=1)(hi:int=1):
    actualOldOccupiedESelected432 .companion good hard int F=0:=by
  simp [actualOldOccupiedESelected432,actualOldOccupiedERaw432,
    actualOldOccupiedEPrincipal432,hg,hh,hi]

/-- On the true principal nonzero support, exact strict current
good and hard=1 receipts follow from the original complete
remote small-noise geometry. Thus one same unmasked E germ is
sufficient there, with no read through a bad indicator. -/
theorem actualOldOccupiedEPrincipalProtected432(int hard:ℝ)(good:Bool)(F:Ext)
    (h: int≠0→good=true∧hard=1):
    actualOldOccupiedEPrincipal432 int hard F=(int:ℂ) • F:=by
  by_cases hi:int=0
  · simp [actualOldOccupiedEPrincipal432,hi]
  · simp [actualOldOccupiedEPrincipal432,hi,(h hi).2]

/-- The selector/variant and guard fields attach to each
ORIGINAL numbered exponent occurrence. No separate E-key
family or factorial per principal/companion role. All values
are read at the same current chart. -/
structure ActualOldOccupiedPriorGuard432 where
  remote:Copy→Bool
  variant:Copy→ActualOldOccupiedEVariant432
  valid:∀c,actualOldOccupiedEVariantValid432 (remote c) (variant c)
  good:Copy→Bool
  hardE:Copy→ℝ
  intE:Copy→ℝ
  principalMargin:∀c,remote c=true→intE c≠0→good c=true∧hardE c=1
  outsideK:K→Bool
  hardK:K→ℝ

def actualOldOccupiedGuardedPrior432(T:Prior)(R:ActualOldOccupiedPriorGuard432 (E:=E)(K:=K)(mult:=mult)):
    Prior where
  oldE c I:=actualOldOccupiedESelected432 (R.variant c) (R.good c) (R.hardE c) (R.intE c) (T.oldE c I)
  oldK k I:=if R.outsideK k=true ∧ R.hardK k≠0 then (R.hardK k:ℂ) • T.oldK k I else 0
  optional:=fun _=>1

theorem actualOldOccupiedGuardedOptionalUnit432(T:Prior)
    (R:ActualOldOccupiedPriorGuard432 (E:=E)(K:=K)(mult:=mult))(u:Optional):
    (actualOldOccupiedGuardedPrior432 T R).optional u=1:=rfl

/-- K's true own assigned flag predicate is part of the original
emitted coefficient; the outside-good test and hard protector
do not create it or drop its flag-read halo. -/
theorem actualOldOccupiedGuardedKOwnZero432(T:Prior)
    (R:ActualOldOccupiedPriorGuard432 (E:=E)(K:=K)(mult:=mult))(k:K)
    (I:Finset Mark)(h: T.oldK k I=0):
    (actualOldOccupiedGuardedPrior432 T R).oldK k I=0:=by
  simp [actualOldOccupiedGuardedPrior432,h]

/-- Literal actual current incoming good-set predicate over the
physical prior support. For K use X\J, not the own flag set. -/
def actualOldOccupiedIncomingGood432(U:Config N.val)(t:ℝ)(X:Finset (Site N.val)):Bool:=by
  classical
  exact decide (∀x∈X,actualOldIncomingFlagBad432 U t x=false)

def actualOldOccupiedIncomingGoodReads432(X:Finset (Site N.val)):Finset (Link N.val):=
  X.biUnion actualOldIncomingFlagCompleteReads432

theorem actualOldOccupiedIncomingGoodReadEq432(U V:Config N.val)(t:ℝ)(X:Finset (Site N.val))
    (h:∀e∈actualOldOccupiedIncomingGoodReads432 X,U e=V e):
    actualOldOccupiedIncomingGood432 U t X=actualOldOccupiedIncomingGood432 V t X:=by
  classical
  have he:∀x∈X,actualOldIncomingFlagBad432 U t x=actualOldIncomingFlagBad432 V t x:=by
    intro x hx
    apply actualOldIncomingFlagCompleteReadEq432
    intro e he
    exact h e (Finset.mem_biUnion.mpr ⟨x,hx,he⟩)
  unfold actualOldOccupiedIncomingGood432
  congr 1
  apply propext
  simp_rw [he _]
end
end Step17Source.Occupied.Marked