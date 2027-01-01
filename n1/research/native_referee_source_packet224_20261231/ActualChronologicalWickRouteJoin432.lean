import ActualChronologicalPhysicalHeldChart432
import ActualThreeListBranchPathAllOutput432

/-! Physical selected path assignments BEFORE the component graph.
Each true paired send retains both source records and its actual
complete path guard. Accept has no new numerical factor. The
literal old read bank is unchanged; added route vertices carry
exactly the dependencies of the selected primitive occurrence.
Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualWickGeneratedBase851 XuGap.ActualRecordPathAssignments851
  XuGap.ActualWickOrderedRecords851 XuGap.ActualOrderedPathProduct851
  XuGap.ActualWickRecordDecoration851 XuGap.ActualExteriorCoefficientRead851
  XuGap.ActualPathMatrixWickRead851
open OriginalActualCompletePathMatrix948
open scoped BigOperators
variable {K Out:Type*}[Fintype K][Fintype Out][LinearOrder Out]
variable {n:ℕ}(key:Fin n↪K)(O:PathMatrix K Out)(C:PathMatrix K K)

abbrev ActualWickPhysicalChoice (i:Fin n):=
  SlotChoice (O:=fun j=>OpenOccurrence key O j) (P:=fun i j=>C.Path (key i) (key j)) i

variable (d:∀i,ActualWickPhysicalChoice key O C i)
variable (t:WickRecord (Fin n))

/-- One exact assignment coefficient; the native generated W sums
these, with actual matching/sign and not a new unsigned Wick rule. -/
def actualSelectedWickAssignment (h:ℝ):ExteriorAlgebra ℂ (Out→₀ℂ):=
  t.sign • actualOrderedProduct n (fun i=>markedSlotValue
    (actualRecordDecoration (Function.Embedding.refl _) t.pairs)
    (openCoefficient key O) (fun i j=>pairCoefficient key C i (key j))
      (fun _ p=>p.1) h i (d i))

theorem actualSelectedWickAssignment_read (h:ℝ)(out:Finset Out):
    actualOutputCoefficient out (actualSelectedWickAssignment key O C d t h)=
      actualRecordPathRead (openCoefficient key O)
        (fun i j=>pairCoefficient key C i (key j)) (fun _ p=>p.1) h out t d:=rfl

variable {V:Type*}[DecidableEq V][Fintype V]
variable (origin:Fin n→Finset V)
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable (D:V→ActualOutputDecoratedRead N M)

variable (openRead:∀i,OpenOccurrence key O i→ActualOutputDecoratedRead N M)
variable (pairRead:∀i j,C.Path (key i) (key j)→ActualOutputDecoratedRead N M)

/-- Sources of this selected Wick term. Path choices and source
occurrences are literal; they precede the output component graph.
If a raw product was centered/CAR-reduced, origin contains the
actual full pre-reduction read record(s), including deleted slots. -/
def actualWickRouteOrigin (i:Fin n):Finset V:=
  match d i with
  | .inl _=>origin i
  | .inr (.inl p)=>origin i∪origin p.1
  | .inr (.inr _)=>origin i

def actualWickRouteNumericSupport (i:Fin n):Finset (NativeSite M.val):=
  match d i with
  | .inl p=>projectedDecoratedSupport N M L cutN (openRead i p)
  | .inr (.inl p)=>projectedDecoratedSupport N M L cutN (pairRead i p.1 p.2)
  | .inr (.inr _)=>∅

/-- Numerical route support plus literal incident source anchors.
The source support unions here are within the same actual joined
component, never new numerical evaluations or probability factors. -/
def actualWickRouteSupport (i:Fin n):Finset (NativeSite M.val):=
  actualWickRouteNumericSupport key O C d N M L cutN openRead pairRead i ∪
  (actualWickRouteOrigin key O C d origin i).biUnion
    (fun v=>projectedDecoratedSupport N M L cutN (D v))

def actualWickAugmentedSupport:V⊕Fin n→Finset (NativeSite M.val)
  | .inl v=>projectedDecoratedSupport N M L cutN (D v)
  | .inr i=>actualWickRouteSupport key O C d origin N M L cutN D openRead pairRead i

/-- Join on actual output support, with selected route occurrences as
geometrical vertices. They do not multiply the W polynomial twice. -/
def actualWickAugmentedGraph:SimpleGraph (V⊕Fin n):=
  XuGap.mixedPackingGraph944
    (actualWickAugmentedSupport key O C d origin N M L cutN D openRead pairRead)

theorem actualWickRouteOrigin_join (i:Fin n)(v:V)
    (hv:v∈actualWickRouteOrigin key O C d origin i)
    (hS:(projectedDecoratedSupport N M L cutN (D v)).Nonempty):
    (actualWickAugmentedGraph key O C d origin N M L cutN D openRead pairRead).Reachable
      (.inl v) (.inr i):=by
  obtain ⟨x,hx⟩:=hS
  apply SimpleGraph.Adj.reachable
  refine ⟨by simp,?_⟩
  intro hd
  exact (Finset.disjoint_left.mp hd) hx (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨v,hv,hx⟩))

/-- A genuine paired send connects its two actual source records,
even when their original supports were disjoint and neither has
nonzero open output. Complete path/negative query reads are
retained by this same route vertex. -/
theorem actualWickSendJoinsSources (i j:Fin n)(p:C.Path (key i) (key j))
    (hd:d i=.inr (.inl ⟨j,p⟩))(v w:V)(hv:v∈origin i)(hw:w∈origin j)
    (hS:(projectedDecoratedSupport N M L cutN (D v)).Nonempty)
    (hT:(projectedDecoratedSupport N M L cutN (D w)).Nonempty):
    (actualWickAugmentedGraph key O C d origin N M L cutN D openRead pairRead).Reachable
      (.inl v) (.inl w):=by
  have hv':v∈actualWickRouteOrigin key O C d origin i:=by
    simp [actualWickRouteOrigin,hd,hv]
  have hw':w∈actualWickRouteOrigin key O C d origin i:=by
    simp [actualWickRouteOrigin,hd,hw]
  exact (actualWickRouteOrigin_join key O C d origin N M L cutN D openRead pairRead i v hv' hS).trans
    (actualWickRouteOrigin_join key O C d origin N M L cutN D openRead pairRead i w hw' hT).symm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualSelectedWickAssignment_read
#print axioms Step17Source.Occupied.Marked.actualWickSendJoinsSources
