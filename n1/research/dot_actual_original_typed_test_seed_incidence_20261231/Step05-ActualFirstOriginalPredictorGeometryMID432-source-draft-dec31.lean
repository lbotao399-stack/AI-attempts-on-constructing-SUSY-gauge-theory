import Step05ActualFirstOriginalPredictorRegisteredLabels432
import OriginalActualReplicaParent851

/-! Literal original centered root lift for each tested MID stored
edge, using same quotient as the actual centered replica. At a wrap,
the root may be N in the common cover, not reselected modulo N.
One actual crossing yields the precise coarse bond for its
discrepancy. Extra original negative/guard routes retained. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualRepairReferenceCell851
variable (N M:ℕ+)(L J:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

def actualOriginalMIDRootLift432 (x:Site N.val):PredictorLift432:=
  fun j=>(L:ℤ)*((((coord x j).val+(L-1)/2)/L:ℕ):ℤ)

def actualOriginalMIDVertexLift432 (x:Site N.val):PredictorLift432:=
  fun j=>(coord x j).val

/-- Arithmetic of the actual positive odd centered quotient on the
common cover. Both negative half-cell displacement and wrap are
handled before modular projection. -/
theorem actualOriginalMIDRootLift_centered432 (x:Site N.val)(j:Fin 4)
    (hL:0<L)(hOdd:L%2=1):
    -(((L-1)/2:ℕ):ℤ)≤
      actualOriginalMIDVertexLift432 N x j-actualOriginalMIDRootLift432 N L x j ∧
    actualOriginalMIDVertexLift432 N x j-actualOriginalMIDRootLift432 N L x j≤
      (((L-1)/2:ℕ):ℤ):=by
  let a:ℕ:=(coord x j).val
  let h:ℕ:=(L-1)/2
  let q:ℕ:=(a+h)/L
  let r:ℕ:=(a+h)%L
  have hdiv:r+L*q=a+h:=Nat.mod_add_div _ _
  have hmod:r<L:=Nat.mod_lt _ hL
  have hodd:L=2*h+1:=by dsimp [h];omega
  have he:((r:ℤ)+(L:ℤ)*(q:ℤ))=(a:ℤ)+(h:ℤ):=by exact_mod_cast hdiv
  have hr:0≤(r:ℤ):=by positivity
  have hr2:(r:ℤ)<L:=by exact_mod_cast hmod
  have hodd':(L:ℤ)=2*(h:ℤ)+1:=by exact_mod_cast hodd
  change -(h:ℤ)≤(a:ℤ)-(L:ℤ)*(q:ℤ) ∧
    (a:ℤ)-(L:ℤ)*(q:ℤ)≤(h:ℤ)
  constructor <;> linarith

/-- Same positive stored edge's lifted endpoint, even across the
periodic seam. The original common-cover receipt is separate. -/
def actualOriginalMIDEdgeVertices432 (e:Link N.val):Finset PredictorLift432:=by
  classical
  let x:=actualOriginalMIDVertexLift432 N e.1
  exact {x,actualPredictorLiftStep432 x e.2}

/-- Original fixed D_y half-side is read by physical coarse root.
A crossing uses the same actual positive coarse bond and both
actual endpoint patches. Internal link needs only its centered tree
cell; other actual original guard vertices are retained as extra. -/
def actualOriginalMIDPredictorGeometry432
    (halfSide:Site M.val→ℕ)
    (extra:Link N.val→Finset PredictorLift432)(e:Link N.val):
    Finset PredictorLift432:=by
  classical
  let root:=actualOriginalMIDRootLift432 N L e.1
  let y:=physicalParent (m:=M.val) L e.1
  let ext:=actualOriginalMIDEdgeVertices432 N e∪extra e
  exact if crosses L e.1 e.2 then
    actualFirstOriginalPredictorCrossingGeometry432 root L J
      (halfSide y) (halfSide (advance y e.2)) e.2 ext
    else actualPredictorCenteredLiftPatch432 root ((L-1)/2)∪ext

/-- Direct real discrepancy bond of the original clip predicate,
plus all additional originally declared neighbor/negative guard
bond labels. Internal crossing false contributes no direct bond. -/
def actualOriginalMIDPredictorDiscrepancyBonds432
    (extra:Link N.val→Finset (Link M.val))(e:Link N.val):
    Finset (Link M.val):=by
  classical
  exact (if crosses L e.1 e.2 then
      {(physicalParent L e.1,e.2)} else ∅)∪extra e

theorem actualOriginalMIDPredictorDiscrepancy_mem432
    (extra:Link N.val→Finset (Link M.val))(e:Link N.val)
    (hCross:crosses L e.1 e.2):
    (physicalParent L e.1,e.2)∈
      actualOriginalMIDPredictorDiscrepancyBonds432 N M L extra e:=by
  classical
  simp [actualOriginalMIDPredictorDiscrepancyBonds432,hCross]

theorem actualOriginalMIDPredictorGeometry_nonempty432
    (halfSide:Site M.val→ℕ)(extra:Link N.val→Finset PredictorLift432)
    (e:Link N.val):
    (actualOriginalMIDPredictorGeometry432 N M L J halfSide extra e).Nonempty:=by
  classical
  refine ⟨actualOriginalMIDVertexLift432 N e.1,?_⟩
  unfold actualOriginalMIDPredictorGeometry432
  split <;> simp [actualFirstOriginalPredictorCrossingGeometry432,
    actualPredictorCrossingGeometry432,actualOriginalMIDEdgeVertices432]

variable {F B C K:Type*}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C]
variable (X:Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
variable (cutFine:Paper.Lattice (N*2))(cutMid:Paper.Lattice N)

def actualFirstMIDPredictorFineTests432
    (halfSide:Site M.val→ℕ)(extra:Link N.val→Finset PredictorLift432)
    (e:Link N.val):Finset F:=
  let S:=actualOriginalMIDPredictorGeometry432 N M L J halfSide extra e
  actualOriginalPredictorFineRectangleCutTests432 N X cutMid cutFine
    (actualPredictorHullVertices432 S
      (actualOriginalMIDPredictorGeometry_nonempty432 N M L J halfSide extra e))

def actualFirstMIDPredictorNoiseTests432
    (extra:Link N.val→Finset (Link M.val))(e:Link N.val):Finset B:=
  actualOriginalPredictorNoiseTests432 X
    (actualOriginalMIDPredictorDiscrepancyBonds432 N M L extra e)

/-- Original declared coarse neighbor/negative query vertices are
not generated from numerical values. Their actual finite geometry,
when present, determines the literal C face tests. -/
def actualFirstMIDPredictorCoarseTests432
    (extra:Link N.val→Finset PredictorLift432)(e:Link N.val):Finset C:=by
  classical
  exact if h:(extra e).Nonempty then
    actualOriginalPredictorCoarseRectangleTests432 X
      (actualPredictorHullVertices432 (extra e) h)
    else ∅

variable {FC CC:Type*}
variable (CF:CellComplex (n:=(N*2).val)(Cell:=FC))
variable (CO:CellComplex (n:=M.val)(Cell:=CC))

/-- The actual finite possible-C producer in first hard2 geometry.
The remaining original extras are complete original negative and
priority/window/guard query registrations in the same lift. No
numeric comparison enters the C parser. Fixed original ordering is
carried separately by actualMidRegionOf432. -/
def actualFirstOriginalGeometricPossibleChangedMID432
    (halfSide:Site M.val→ℕ)
    (fineExtra coarseExtra:Link N.val→Finset PredictorLift432)
    (noiseExtra:Link N.val→Finset (Link M.val))
    (Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite M.val)):Finset (Link N.val):=
  actualFirstOriginalPossibleChangedMID432 N M L X CF CO cutFine cutMid
    (actualFirstMIDPredictorFineTests432 N M L J X cutFine cutMid halfSide fineExtra)
    (actualFirstMIDPredictorCoarseTests432 N M X coarseExtra)
    (actualFirstMIDPredictorNoiseTests432 N M L X noiseExtra)
    Sf Sn Bad

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOriginalMIDPredictorDiscrepancy_mem432
