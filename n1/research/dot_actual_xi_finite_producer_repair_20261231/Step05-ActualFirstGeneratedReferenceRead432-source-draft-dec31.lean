import ActualOccupiedHeldPhysicalRepairPair432
import OriginalActualRepairScheduleLocalReads851
import OriginalActualRepairedRouteReadSupport851
import OriginalActualRepairMarkHaloLocality851
import ActualChronologicalProjectedSupport432

/-! Literal generated finite selected repair frame binding: the
original schedule already proves all first-fit candidate tests and
lower-closure reads are local. Remove an independent endpoint fit
equality premise when the ACTUAL selected fits are that schedule on
the same actual held C/rank/net/instruction record. No assertion of
the complete changing-selection geometry or uniform Cb tube. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
  XuGap.ActualRepairReferenceSchedule851 XuGap.ActualRepairReferenceGenerated851
  XuGap.ActualRepairFramedReference851 XuGap.ActualRepairScheduleLocalReads851
  XuGap.ActualRepairedGaugeFrame851 XuGap.ActualRepairedRouteReadSupport851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeSignedRootedPredictor851
variable {n:ℕ}[NeZero n]{Cell:Type}
variable (C:CellComplex (n:=n)(Cell:=Cell))

def actualFirstGeneratedReferenceFit432 (U:Config n)(G:Site n→SU2)
    (a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)(net:Cell→List (Site n→SU2))(K:ℕ):Frames n Cell:=
  scheduleFrames C (gaugeFrame G U) a R rank net K

/-- Exact physical held reference value; use inverse Haar argument
in framedReference because actualOccupiedReferenceField first
applies G, then undoes it. -/
theorem actualFirstGeneratedReferenceBind432
    (U:Config n)(G:Site n→SU2)(a:ℝ)(R:ℕ→ℝ)
    (rank:Cell→ℕ)(net:Cell→List (Site n→SU2))(K:ℕ):
    actualOccupiedReferenceField U G C a
      (actualFirstGeneratedReferenceFit432 C U G a R rank net K)=
    framedReference C U (fun x=>(G x)⁻¹) a R rank net K:=by
  unfold actualOccupiedReferenceField actualFirstGeneratedReferenceFit432
    framedReference generatedReference
  simp only [inv_inv]

/-- Exact fixed-instruction numerical link locality, including
ALL finite first-fit failed candidates via original lowerClosure
induction. No independent endpoint fit equality. -/
theorem actualFirstGeneratedReferenceLocal432
    (U V:Config n)(G H:Site n→SU2)(a:ℝ)(R:ℕ→ℝ)
    (rank:Cell→ℕ)(net:Cell→List (Site n→SU2))(K:ℕ)(e:Link n)
    (h:∀l∈C.closure (C.owns e),U l=V l)
    (hf:∀x∈frameReads (C.closure (C.owns e)),G x=H x):
    actualOccupiedReferenceField U G C a
      (actualFirstGeneratedReferenceFit432 C U G a R rank net K) e=
    actualOccupiedReferenceField V H C a
      (actualFirstGeneratedReferenceFit432 C V H a R rank net K) e:=by
  rw [actualFirstGeneratedReferenceBind432,actualFirstGeneratedReferenceBind432]
  exact framedReferenceLocalAt C U V (fun x=>(G x)⁻¹) (fun x=>(H x)⁻¹)
    a R rank net K e h (fun x hx=>congrArg Inv.inv (hf x hx))

/-- Actual route read union is exact original owner closures; both
Haar frame endpoints retained by original frameReads. The grouped
comparison routes require only their union, not extra fill reads. -/
theorem actualFirstGeneratedReferenceRouteLocal432
    (U V:Config n)(G H:Site n→SU2)(a:ℝ)(R:ℕ→ℝ)
    (rank:Cell→ℕ)(net:Cell→List (Site n→SU2))(K:ℕ)
    (x:Site n)(p q:List Step)(i j:Fin 3)
    (h:∀e∈routeOwnerReads C x p∪routeOwnerReads C x q,U e=V e)
    (hf:∀z∈frameReads (routeOwnerReads C x p∪routeOwnerReads C x q),G z=H z):
    actualRouteEntry (actualOccupiedReferenceField U G C a
      (actualFirstGeneratedReferenceFit432 C U G a R rank net K)) x p i j-
    actualRouteEntry (actualOccupiedReferenceField U G C a
      (actualFirstGeneratedReferenceFit432 C U G a R rank net K)) x q i j=
    actualRouteEntry (actualOccupiedReferenceField V H C a
      (actualFirstGeneratedReferenceFit432 C V H a R rank net K)) x p i j-
    actualRouteEntry (actualOccupiedReferenceField V H C a
      (actualFirstGeneratedReferenceFit432 C V H a R rank net K)) x q i j:=by
  simp_rw [actualFirstGeneratedReferenceBind432]
  exact repairedGroupedDifferenceLocal C U V (fun x=>(G x)⁻¹) (fun x=>(H x)⁻¹)
    a R rank net K x p q i j h (fun z hz=>congrArg Inv.inv (hf z hz))

#print axioms actualFirstGeneratedReferenceBind432
#print axioms actualFirstGeneratedReferenceLocal432
#print axioms actualFirstGeneratedReferenceRouteLocal432
end Step17Source.Occupied.Marked

/-! Concrete coarse reference output read callback: raw closure,
Haar endpoints, and original instruction coordinate query centers
with the exact original c+2 independence padding. The selected
instruction centers are a producer obligation, not chosen anew. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairedRouteReadSupport851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeH2OwnerJoin851
variable {N M:ℕ+}{Cell:Type}
local instance : NeZero M.val:=⟨M.ne_zero⟩

def actualCoarseReferenceClosure432 (C:CellComplex (n:=M.val)(Cell:=Cell))
    (cutC:Paper.Lattice M)(e:Paper.Lattice M×Fin 4):Finset (Link M.val):=
  C.closure (C.owns ((siteEquiv M cutC).symm e.1,e.2))

def actualCoarseReferenceFrameSites432 (C:CellComplex (n:=M.val)(Cell:=Cell))
    (cutC:Paper.Lattice M)(e:Paper.Lattice M×Fin 4):Finset (NativeSite M.val):=
  (frameReads (actualCoarseReferenceClosure432 C cutC e)).image toNativeSite

/-- Exact ξ-dependence separation padding at native instruction
coordinate centers (not an independent copy of underlying colors). -/
def actualInstructionCenterPadding432 (S:Finset (NativeSite M.val))(c:ℕ):
    Finset (NativeSite M.val):=by
  classical
  exact Finset.univ.filter (fun x=>∃s∈S,nativeSupDist s x≤c+2)

theorem actualInstructionCenterPadding_mem432
    (S:Finset (NativeSite M.val))(c:ℕ)(s x:NativeSite M.val)
    (hs:s∈S)(h:nativeSupDist s x≤c+2):
    x∈actualInstructionCenterPadding432 S c:=by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,hs,h⟩

theorem actualInstructionCenterPadding_self432
    (S:Finset (NativeSite M.val))(c:ℕ)(s:NativeSite M.val)(hs:s∈S):
    s∈actualInstructionCenterPadding432 S c:=by
  apply actualInstructionCenterPadding_mem432 S c s s hs
  rw [nativeSupSelf]
  omega

theorem actualInstructionPaddingSeparated432
    (S T:Finset (NativeSite M.val))(c:ℕ)
    (h:Disjoint (actualInstructionCenterPadding432 S c)
      (actualInstructionCenterPadding432 T c))
    (s t:NativeSite M.val)(hs:s∈S)(ht:t∈T):
    c<nativeSupDist s t:=by
  by_contra! hdist
  exact (Finset.disjoint_left.mp h)
    (actualInstructionCenterPadding_mem432 S c s t hs (by omega))
    (actualInstructionCenterPadding_self432 T c t ht)

/-- Actual coarse repair numerical closure and original selected
instruction coordinate roster with c=3·384·r. Other actual
comparison priority/seed/window guards are adjoined separately. -/
def actualCoarseReferenceReadSubset432
    (C:CellComplex (n:=M.val)(Cell:=Cell))(cutC:Paper.Lattice M)
    (instructionSites:(Paper.Lattice M×Fin 4)→Finset (NativeSite M.val))
    (r:ℕ)(e:Paper.Lattice M×Fin 4):ActualOutputDecoratedRead N M where
  fine:=⟨∅,[],[],[],[],∅,∅,∅,∅,∅,∅,∅⟩
  output:=actualCoarseReferenceFrameSites432 C cutC e ∪
    actualInstructionCenterPadding432 (instructionSites e) (3*384*r)

#print axioms actualInstructionPaddingSeparated432
end Step17Source.Occupied.Marked