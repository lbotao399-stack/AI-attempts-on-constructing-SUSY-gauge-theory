import ActualOldPhysicalTwoListOwnerDecoration432
import ActualOldProvenanceOwnerGasKey432

/-! Whole site decoration register for the literal two-list
original Regions(2) and Components(3) chronology. Retain
true original tensor leg numbers (not a site set). Spin/color
coordinates are only the expansion of the fixed tensor
leg record; validity and selection are tensor-level.
Source-only: original population/leg-resolution receipt
must come from the actual unaggregated source. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

/-- Keep signed list tag and physical site but no spin or
color. Distinct tensor legs at the same signed site must
remain distinguished by their original occurrence ordinal. -/
def actualOldSignedSite432 {n:ℕ}(s:SignedSlot (Slot n)):SignedSlot (Site n):=
  s.map Prod.fst Prod.fst

def actualOldWholeSiteThreeListSlot432 (s:ActualSlots (Slot N.val)):
    ActualSlots (Site N.val):=
  s.map actualOldSignedSite432 (fun u=>u.map actualOldSignedSite432 actualOldSignedSite432)

inductive ActualOldWholeSiteLegDecoration432
    (n m:ℕ)(Leg OPath PPath:Type) where
  | opened (out:SignedSlot (Site m))(path:OPath)
  | paired (partner:Leg)(path:PPath)

/-- Literal original chosen whole-site tensor term. Leg is
the actual numbered original argument occurrence (including
distinct legs at same site), Owner is its actual selected gas
key, OPath/PPath are the original complete geometrical
path-term labels BEFORE spin/color expansion. The guard list
includes the actual indicated/negative branch reads. -/
structure ActualOldWholeSiteTensorRecord432
    (n m:ℕ)(Leg Owner OPath PPath Read:Type) where
  slot:Leg→ActualSlots (Site n)
  owner:Leg→Owner
  deco:Leg→ActualOldWholeSiteLegDecoration432 n m Leg OPath PPath
  ownReads:Leg→List Read
  guardReads:Owner→List Read
  actualEligible:Owner→Prop

namespace ActualOldWholeSiteTensorRecord432
variable {Leg Owner OPath PPath Read:Type}[Fintype Leg][DecidableEq Leg]
variable (R:ActualOldWholeSiteTensorRecord432 N.val M.val Leg Owner OPath PPath Read)

/-- Tensor-level pair is undirected. Direction by lesser
individual signed coordinate may change under a spin/color
resolution at the same site. Original own kernel/target and
negative eligibility reads are fixed on the tensor record,
not assigned afresh by the later artificial direction. -/
def pairedWith(i j:Leg):Prop:=
  ∃p,R.deco i=.paired j p

def jointMatching:Prop:=
  ∀i j p,R.deco i=.paired j p→i≠j∧R.deco j=.paired i p

def admitted:Prop:=R.jointMatching∧∀i:Leg,R.actualEligible (R.owner i)

end ActualOldWholeSiteTensorRecord432

variable {Leg Owner OPath PPath Read:Type}[Fintype Leg][DecidableEq Leg]
variable [Fintype (Slot N.val)][Fintype (Slot M.val)]
variable (R:ActualOldWholeSiteTensorRecord432 N.val M.val Leg Owner OPath PPath Read)
variable {k:ℕ}(key:Fin k↪ActualSlots (Slot N.val))
variable (O:PathMatrix (ActualSlots (Slot N.val)) (SignedSlot (Slot M.val)))
variable (P:PathMatrix (ActualSlots (Slot N.val)) (ActualSlots (Slot N.val)))
variable (o:ActualPathReadRegistry432 O Read)(p:ActualPathReadRegistry432 P Read)
variable (d:ActualPhysicalAssignment key O P)

/-- The original numbered tensor-to-coordinate resolution.
This is an actual record receipt, not constructed by sorting
canonical same-site basis letters or inspecting their value.
A true complete geometric-path label is stronger than its
(possibly coincident) read list. -/
structure ActualOldWholeSiteTensorResolution432 where
  leg:Fin k≃Leg
  own:ActualSlots (Slot N.val)→Option Owner
  openGeom:∀i:Fin k,∀j:SignedSlot (Slot M.val),O.Path (key i) j→OPath
  pairGeom:∀i j:Fin k,P.Path (key i) (key j)→PPath
  slot_eq:∀i,actualOldWholeSiteThreeListSlot432 (key i)=R.slot (leg i)
  owner_eq:∀i,own (key i)=some (R.owner (leg i))
  decoration_eq:∀i,match d i with
    | .inl q=>R.deco (leg i)=.opened (actualOldSignedSite432 q.1) (openGeom i q.1 q.2)
    | .inr (.inl q)=>R.deco (leg i)=.paired (leg q.1) (pairGeom i q.1 q.2)
    | .inr (.inr _)=>∃j p,R.deco (leg i)=.paired j p
  completeOwnRead:∀i,v∈actualAssignedSlotReadList432 key O P o p
    (fun s=>[]) (fun s=>[]) i (d i)→
      v∈R.ownReads (leg i)∨∃j p,R.deco (leg i)=.paired j p∧v∈R.ownReads j

/-- Eligibility is the SAME fixed tensor record for every
valid spin/color resolution. A separate coordinate matching
order is still used for signed Wick coefficients; it cannot
be an extra principal/companion eligibility test. -/
theorem actualOldWholeSiteTensorAdmittedSame432
    (a:ActualOldWholeSiteTensorResolution432 R key O P o p d)
    (h:R.admitted):
    ∀i:Fin k,R.actualEligible (R.owner (a.leg i)):=by
  intro i
  exact h.2 (a.leg i)

/-- If the actual coordinate matching sends i to j, the
true fixed tensor partner of the acceptor is precisely
that sender. The accepting branch cannot silently name
a separate tensor leg. Original coordinate matching
validity supplies the unique actual send to each acceptor. -/
theorem actualOldWholeSiteTensorSendPartner432
    (a:ActualOldWholeSiteTensorResolution432 R key O P o p d)
    (h:R.jointMatching)(i j:Fin k)(q:P.Path (key i) (key j))
    (hd:d i=.inr (.inl ⟨j,q⟩)):
    R.deco (a.leg i)=.paired (a.leg j) (a.pairGeom i j q)∧
    R.deco (a.leg j)=.paired (a.leg i) (a.pairGeom i j q):=by
  have he:=a.decoration_eq i
  rw [hd] at he
  exact ⟨he,(h (a.leg i) (a.leg j) (a.pairGeom i j q) he).2⟩

theorem actualOldWholeSiteTensorAcceptActualPartner432
    (a:ActualOldWholeSiteTensorResolution432 R key O P o p d)
    (h:R.jointMatching)(j:Fin k)
    (hSender:∃i:Fin k,∃q:P.Path (key i) (key j),d i=.inr (.inl ⟨j,q⟩)):
    ∃i:Fin k,∃q:P.Path (key i) (key j),
      d i=.inr (.inl ⟨j,q⟩)∧
      R.deco (a.leg j)=.paired (a.leg i) (a.pairGeom i j q):=by
  obtain ⟨i,q,hi⟩:=hSender
  exact ⟨i,q,hi,(actualOldWholeSiteTensorSendPartner432 R key O P o p d a h i j q hi).2⟩

end
end Step17Source.Occupied.Marked
