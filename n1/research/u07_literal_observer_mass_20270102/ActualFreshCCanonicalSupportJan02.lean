import ActualOldC234BasedChordBridgeJan02
import B7ActualOldComponentExplicitUsedMarginal432
import ActualClassicalFullHPositiveFaceRecord432

/-! Source-only fresh original C-support choice. All true ordered paths
remain in the coefficient; the finite sets below are only dependency
registries. This is chosen at the original support-choice stage before
selection/fit, never substituted for a larger already recorded support.
The original C3/C4 alias equality and complete existing read-list
registration remain true source receipts, not inferred from geometry.
No new native replay is claimed. -/
noncomputable section
namespace Step17Source.Occupied.ExplicitRawC234Jan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators

variable {N : ℕ+}
local instance : NeZero N.val := ⟨N.ne_zero⟩

/-- The actual fixed ordered positive-based record geometry. No
covariance, price or random input may be chosen by this structure. -/
structure ActualFreshCRecordGeometry (N : ℕ+) (d : ℕ) where
  root : Paper.Lattice N
  route : Fin d → List Step
  plane : Fin d → ActualStationaryPlane

def actualFreshC2Geometry (r : ActualOldLoopC2Record432 N) :
    ActualFreshCRecordGeometry N 2 := ⟨r.root,r.route,r.plane⟩

def actualFreshC3Geometry (r : ActualOrdinaryClassicalC3Record N) :
    ActualFreshCRecordGeometry N 3 := ⟨r.root,r.route,r.plane⟩

def actualFreshC4Geometry (r : ActualOrdinaryClassicalC4Record N) :
    ActualFreshCRecordGeometry N 4 := ⟨r.root,r.route,r.plane⟩

variable {d : ℕ}

def actualFreshCBasedReads (G : ActualFreshCRecordGeometry N d) :
    List (ActualStationaryLink N) :=
  (List.ofFn fun j : Fin d => actualStationaryBasedReads G.root
    ⟨G.route j,.face (G.plane j).val.1 (G.plane j).val.2,1⟩).flatten

def actualFreshCNumerical (cut : Paper.Lattice N)
    (G : ActualFreshCRecordGeometry N d) : Finset (Link N.val) :=
  actualCGuardReadLinks cut (actualFreshCBasedReads G)

/-- Fixed original fresh choice: root and every actual based path/face
vertex. The one-time flag test endpoints belong to the integration
registry, NOT recursively to the numerical good-predicate set. -/
def actualFreshCSupport (cut : Paper.Lattice N)
    (G : ActualFreshCRecordGeometry N d) : Finset (Site N.val) :=
  insert ((siteEquiv N cut).symm G.root) (actualCGuardEndpoints (actualFreshCNumerical cut G))

theorem actualFreshC_root_mem (cut : Paper.Lattice N)
    (G : ActualFreshCRecordGeometry N d) :
    (siteEquiv N cut).symm G.root ∈ actualFreshCSupport cut G := by
  simp [actualFreshCSupport]

theorem actualFreshC_endpoints (cut : Paper.Lattice N)
    (G : ActualFreshCRecordGeometry N d) :
    actualCGuardEndpoints (actualFreshCNumerical cut G) ⊆ actualFreshCSupport cut G := by
  intro x hx
  exact Finset.mem_insert_of_mem hx

theorem actualFreshC_face_links (cut : Paper.Lattice N)
    (G : ActualFreshCRecordGeometry N d) (j : Fin d) :
    actualOldIncomingFaceLinks432 (actualCGuardRegisteredFace cut G.root (G.route j) (G.plane j)) ⊆
      actualFreshCNumerical cut G := by
  classical
  intro e he
  have H := actualCGuardBasedFaceNativeReads cut G.root (G.route j) (G.plane j) 1 he
  unfold actualCGuardReadLinks at H
  rcases Finset.mem_image.mp H with ⟨p,hp,hpe⟩
  unfold actualFreshCNumerical actualCGuardReadLinks actualFreshCBasedReads
  refine Finset.mem_image.mpr ⟨p,List.mem_toFinset.mpr ?_,hpe⟩
  apply List.mem_flatten.mpr
  refine ⟨actualStationaryBasedReads G.root
    ⟨G.route j,.face (G.plane j).val.1 (G.plane j).val.2,1⟩,?_,?_⟩
  · exact List.mem_ofFn.mpr ⟨j,rfl⟩
  · exact List.mem_toFinset.mp hp

theorem actualFreshC_face_vertices (cut : Paper.Lattice N)
    (G : ActualFreshCRecordGeometry N d) (j : Fin d) :
    actualOldIncomingFaceVertices432 (actualCGuardRegisteredFace cut G.root (G.route j) (G.plane j)) ⊆
      actualFreshCSupport cut G :=
  (actualCGuardFaceVerticesCovered _).trans
    ((actualCGuardEndpoints_mono (actualFreshC_face_links cut G j)).trans
      (actualFreshC_endpoints cut G))

/-- Exact tracked old C2 flatten equality, not just inclusion. -/
theorem actualFreshC2_numerical (cut : Paper.Lattice N) (r : ActualOldLoopC2Record432 N) :
    actualFreshCNumerical cut (actualFreshC2Geometry r)=actualC2GuardNumericalLinks cut r := by
  rfl

/-- If the already stored old C3/C4 read registry is larger than the
canonical based source, keep it; these are the literal exact equality
receipts necessary to identify a legacy registry with the fresh choice.
They are not assumed from an unrelated numerical equality. -/
theorem actualFreshC3_numerical (cut : Paper.Lattice N) (r : ActualOrdinaryClassicalC3Record N)
    (h : actualClassicalC3ReadList r = actualFreshCBasedReads (actualFreshC3Geometry r)) :
    actualFreshCNumerical cut (actualFreshC3Geometry r)=actualC3GuardNumericalLinks cut r := by
  unfold actualFreshCNumerical actualC3GuardNumericalLinks
  rw [h]

theorem actualFreshC4_numerical (cut : Paper.Lattice N) (r : ActualOrdinaryClassicalC4Record N)
    (h : actualClassicalC4ReadList r = actualFreshCBasedReads (actualFreshC4Geometry r)) :
    actualFreshCNumerical cut (actualFreshC4Geometry r)=actualC4GuardNumericalLinks cut r := by
  unfold actualFreshCNumerical actualC4GuardNumericalLinks
  rw [h]

/-- One actual whole-site bad test is evaluated on X only; all negative
answers and physical plaquette endpoints appear in its one-time input
read set. No iterative flag closure. -/
def actualFreshCFlagReads (cut : Paper.Lattice N)
    (G : ActualFreshCRecordGeometry N d) : Finset (Link N.val) :=
  actualOldOccupiedIncomingGoodReads432 (actualFreshCSupport cut G)

/-- `extraRawU` is precisely any additional actual original raw-U
external integration/assignment predicate/input read registry of
the original raw scalar. Internal numerical/predicate dependencies
require a larger declared X at support choice (not this pure-C builder).
Other V-only/tag assignment read sets belong to the global graph separately;
they are not assigned an artificial hard factor here. -/
def actualFreshCRawReads (cut : Paper.Lattice N)
    (G : ActualFreshCRecordGeometry N d) (extraRawU : Finset (Link N.val)) :
    Finset (Link N.val) :=
  (actualFreshCNumerical cut G ∪ actualFreshCFlagReads cut G) ∪ extraRawU

theorem actualFreshC_numerical_raw (cut : Paper.Lattice N)
    (G : ActualFreshCRecordGeometry N d) (extraRawU : Finset (Link N.val)) :
    actualFreshCNumerical cut G ⊆ actualFreshCRawReads cut G extraRawU := by
  intro e he
  exact Finset.mem_union_left _ (Finset.mem_union_left _ he)

theorem actualFreshC_flag_raw (cut : Paper.Lattice N)
    (G : ActualFreshCRecordGeometry N d) (extraRawU : Finset (Link N.val)) :
    actualFreshCFlagReads cut G ⊆ actualFreshCRawReads cut G extraRawU := by
  intro e he
  exact Finset.mem_union_left _ (Finset.mem_union_right _ he)

theorem actualFreshC_good_face (cut : Paper.Lattice N)
    (G : ActualFreshCRecordGeometry N d) (j : Fin d)
    (U : Config N.val) (tIn : ℝ)
    (hg : actualOldOccupiedIncomingGood432 U tIn (actualFreshCSupport cut G)=true) :
    chord (plaquetteGroup U (actualCGuardRegisteredFace cut G.root (G.route j) (G.plane j)).1
      (orderedFaceAxis (actualCGuardRegisteredFace cut G.root (G.route j) (G.plane j)).2 0)
      (orderedFaceAxis (actualCGuardRegisteredFace cut G.root (G.route j) (G.plane j)).2 1))≤tIn :=
  actualCGuardGoodFromReadSupport U tIn _ _ _
    (actualFreshC_face_links cut G j) (actualFreshC_endpoints cut G) hg

variable {I RR Q : Type} [Fintype I] [DecidableEq I] [Fintype RR]
variable (A : ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (cut : Paper.Lattice N)
variable (fresh : Q → ActualFreshCRecordGeometry N d)
variable (extraRawU : Q → Finset (Link N.val))

/-- The actual finite component's raw registry before creating Used.
The old `otherRaw` includes every other selected role/branch/owner
raw read, not guessed from a numerical zero. The explicit Z registry
remains independent and is unioned by original actualOldComponentCoordinates432. -/
def actualFreshCComponentRaw [DecidableEq Q] (keep : Finset Q)
    (otherRaw : Finset (Link N.val)) : Finset (Link N.val) :=
  otherRaw ∪ keep.biUnion (fun q => actualFreshCRawReads cut (fresh q) (extraRawU q))

theorem actualFreshCComponentRaw_mem [DecidableEq Q] (keep : Finset Q)
    (otherRaw : Finset (Link N.val)) (q : Q) (hq : q∈keep)
    (e : Link N.val) (he : e∈actualFreshCRawReads cut (fresh q) (extraRawU q)) :
    e∈actualFreshCComponentRaw cut fresh extraRawU keep otherRaw := by
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,hq,he⟩)

/-- This is the complete actual one-component Used implication when
A is constructed by the original physical chart from that same merged
raw list and its full explicit Z operands. No extra chart or Gaussian. -/
theorem actualFreshCComponentUsed [DecidableEq Q] (keep : Finset Q)
    (otherRaw : Finset (Link N.val)) (Zreads : Finset I)
    (hUsed : A.used=actualOldComponentCoordinates432 A.w
      (actualFreshCComponentRaw cut fresh extraRawU keep otherRaw) Zreads)
    (q : Q) (hq : q∈keep) (i : I)
    (hi : (A.w.loc i).1∈actualFreshCRawReads cut (fresh q) (extraRawU q)) : i∈A.used := by
  rw [hUsed]
  exact actualOldComponent_raw_mem432 A.w _ Zreads i
    (actualFreshCComponentRaw_mem cut fresh extraRawU keep otherRaw q hq _ hi)

/-- Concrete original raw good/hard callback geometry on the selected
component subtype. `hUsed` is rfl for the original one-Used chart built
from the same Sraw and Zreads (original chart equality theorem). -/
def actualFreshCRawGuardGeometry [DecidableEq Q] (keep : Finset Q)
    (otherRaw : Finset (Link N.val)) (Zreads : Finset I)
    (hUsed : A.used=actualOldComponentCoordinates432 A.w
      (actualFreshCComponentRaw cut fresh extraRawU keep otherRaw) Zreads) :
    ActualCRawGuardGeometry A (Q:={q : Q // q∈keep}) where
  support q := actualFreshCSupport cut (fresh q.val)
  numerical q := actualFreshCNumerical cut (fresh q.val)
  allPotentialU q := actualFreshCRawReads cut (fresh q.val) (extraRawU q.val)
  numericalIn q := actualFreshC_numerical_raw cut _ _
  endpointIn q := actualFreshC_endpoints cut _
  goodReadsIn q := actualFreshC_flag_raw cut _ _
  completeUsed q i hi := actualFreshCComponentUsed A cut fresh extraRawU keep otherRaw Zreads
    hUsed q.val q.property i hi

end Step17Source.Occupied.ExplicitRawC234Jan02
