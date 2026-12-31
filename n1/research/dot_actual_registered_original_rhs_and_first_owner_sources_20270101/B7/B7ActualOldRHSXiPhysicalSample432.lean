import OriginalActualRepairGeneratedRecord851
import XuGap.ActualRepairInstructionJoint948
import XuGap.ActualFiniteSU2OverlapU01

/-! Literal original occupied repair RHS (118.4) raw physical
cycle/mark/frame roster for two independently sampled grids.
Flatten the actual native displacement-cycle sigma without
changing its cycle index, periodization or probability law.
Actual equality of the 948 and 851 cyclic word recursion
is given in the companion source math note; no replay. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualRepairInstructionOrbit851
open XuGap.ActualRepairInstructionJoint948
open XuGap.ActualRepairInstructionCycleWeight948
open scoped BigOperators
noncomputable section

variable (N M:ℕ)[NeZero N][NeZero M](rF rC:ℕ)
local instance : NeZero (384*N):=⟨by have hn:=NeZero.ne N;omega⟩
local instance : NeZero (384*M):=⟨by have hn:=NeZero.ne M;omega⟩
local instance (r:ℕ):DecidableEq (RecordDisplacement r):=Classical.decEq _

abbrev ActualOldRHSPhysicalCycle432(n r:ℕ)[NeZero n]:Type:=
  Σv:RecordDisplacement (384*r),DisplacementCycle (n:=n) v.val.val

def actualOldRHSPhysicalCycleLen432(n r:ℕ)[NeZero n]
    (c:ActualOldRHSPhysicalCycle432 n r):ℕ:=
  cyclePeriod (n:=n) c.1.val.val

local notation "Cycles"=>ActualOldRHSPhysicalCycle432 N rF ⊕ ActualOldRHSPhysicalCycle432 M rC
def actualOldRHSCycleLenPair432:Cycles→ℕ:=
  Sum.elim (actualOldRHSPhysicalCycleLen432 N rF) (actualOldRHSPhysicalCycleLen432 M rC)

abbrev ActualOldRHSAuxPair432:Type:=
  XuGap.ActualNativeFaceSelectorBall851.Site (384*N) ⊕
    XuGap.ActualNativeFaceSelectorBall851.Site (384*M)
abbrev ActualOldRHSFramePair432:Type:=
  XuGap.ActualFiniteSU2OverlapU01.Site N ⊕ XuGap.ActualFiniteSU2OverlapU01.Site M

local instance : DecidableEq Cycles:=Classical.decEq _
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _

variable (q:Colours (actualOldRHSCycleLenPair432 N M rF rC))
variable (m:ActualOldRHSAuxPair432 N M→PhysicalSignedTagGroup)
variable (g:ActualOldRHSFramePair432 N M→XuGap.ActualSU2HaarU01.SU2)
variable (t:ActualOldRHSFramePair432 N M→ℝ)

def actualOldRHSFineColors432:DisplacementFields (n:=N) (384*rF):=
  fun v c k=>q (.inl ⟨v,c⟩) k
def actualOldRHSCoarseColors432:DisplacementFields (n:=M) (384*rC):=
  fun v c k=>q (.inr ⟨v,c⟩) k

def actualOldRHSFineMarks432:ScaledMarks N PhysicalSignedTagGroup:=
  fun x=>m (.inl x)
def actualOldRHSCoarseMarks432:ScaledMarks M PhysicalSignedTagGroup:=
  fun x=>m (.inr x)

def actualOldRHSFineFrame432:
    XuGap.ActualFiniteSU2OverlapU01.Site N→XuGap.ActualFiniteSU2OverlapU01.SU2:=
  fun x=>g (.inl x)
def actualOldRHSCoarseFrame432:
    XuGap.ActualFiniteSU2OverlapU01.Site M→XuGap.ActualFiniteSU2OverlapU01.SU2:=
  fun x=>g (.inr x)
def actualOldRHSFinePriority432: XuGap.ActualFiniteSU2OverlapU01.Site N→ℝ:=
  fun x=>t (.inl x)
def actualOldRHSCoarsePriority432: XuGap.ActualFiniteSU2OverlapU01.Site M→ℝ:=
  fun x=>t (.inr x)

/-- Direct exact physical color and mark lifts used in the
complete per-site actual original finite ξ record. -/
def actualOldRHSFineColorLift432:=actualColorLift (384*rF)
  (actualOldRHSFineColors432 N M rF rC q)
def actualOldRHSCoarseColorLift432:=actualColorLift (384*rC)
  (actualOldRHSCoarseColors432 N M rF rC q)
def actualOldRHSFineAuxLift432:=actualAuxLift (actualOldRHSFineMarks432 N M m)
def actualOldRHSCoarseAuxLift432:=actualAuxLift (actualOldRHSCoarseMarks432 N M m)

/-- Definitional reindex at the original actual stored cycle
position; not an independent site color. -/
theorem actualOldRHSFineCycleRead432
    (v:RecordDisplacement (384*rF))(c:DisplacementCycle (n:=N) v.val.val)
    (k:Fin (cyclePeriod (n:=N) v.val.val)):
    actualCycleColor v.val.val (actualOldRHSFineColors432 N M rF rC q v)
      (cycleEquiv v.val.val (c,k))=q (.inl ⟨v,c⟩) k:=by
  rw [actualCycleColorRead]
  rfl

/-- Actual normalized raw cyclic probability product after
two-grid sigma/sum flattening. hWord is the precise original
cyclic-recursion equality, independently proved mathematically
in the companion note. -/
theorem actualOldRHSColorWeight432
    (hWord:∀n (a:Fin n→Fin 4),cycleProbability n a=
      XuGap.ActualRepairColorWord851.cycLaw n a):
    colourWeight (actualOldRHSCycleLenPair432 N M rF rC) q=
      allDisplacementLaw (384*rF) (actualOldRHSFineColors432 N M rF rC q)*
        allDisplacementLaw (384*rC) (actualOldRHSCoarseColors432 N M rF rC q):=by
  unfold colourWeight allDisplacementLaw cycleProductLaw
  rw [Fintype.prod_sum_type]
  simp only [actualOldRHSCycleLenPair432,Sum.elim_inl,Sum.elim_inr]
  simp_rw [hWord,Fintype.prod_sigma]
  rfl

theorem actualOldRHSMarkWeight432:
    markWeight m=
      scaledMarkLaw N (actualOldRHSFineMarks432 N M m)*
        scaledMarkLaw M (actualOldRHSCoarseMarks432 N M m):=by
  unfold markWeight markPointWeight scaledMarkLaw
  rw [Fintype.prod_sum_type]

end
end Step17Source.Occupied.Marked
