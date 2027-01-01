import ActualFirstRepairDecoratedSupport432
import ActualLemma11PhysicalSeedFlagsAndKIncidence432
import Mathlib.Tactic

/-! Literal first repair part of the original possible-change test
parser. For each actual MID stored link, interrogate the two real
hard-fine half-link owner closures and (only on its true crossing)
the coarse replica's actual owner closure. Every actual physical
nondegenerate plaquette wholly in those closures is in the weak-test
roster. The original predictor proof-fill and discrepancy stencils
must be added separately; these are not merely numeric link reads.
-/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairReferenceCell851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {F B C K:Type*}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C]
variable (X:Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
variable {FC CC:Type*}
variable (CF:CellComplex (n:=(N*2).val)(Cell:=FC))
variable (CO:CellComplex (n:=M.val)(Cell:=CC))
variable (cutFine:Paper.Lattice (N*2))(cutMid:Paper.Lattice N)

def actualOriginalNativeFaceStoredLinks432 {n:ℕ}[NeZero n]
    (x:Site n)(i j:Fin 4):Finset (Link n):=
  {(x,i),(advance x i,j),(advance x j,i),(x,j)}

def actualFirstFineOwnedRepairWeakFaces432 (e:Link N.val):Finset F:=by
  classical
  let q:=actualNativeMidHalfRead432 N cutFine cutMid e
  exact Finset.univ.filter fun p=>X.fμ p≠X.fν p ∧
    (actualOriginalNativeFaceStoredLinks432 (X.fx p) (X.fμ p) (X.fν p)⊆CF.closure (CF.owns q.1) ∨
     actualOriginalNativeFaceStoredLinks432 (X.fx p) (X.fμ p) (X.fν p)⊆CF.closure (CF.owns q.2))

def actualFirstCoarseOwnedRepairWeakFaces432 (e:Link N.val):Finset C:=by
  classical
  exact if crosses L e.1 e.2 then
    Finset.univ.filter fun p=>X.cμ p≠X.cν p ∧
      actualOriginalNativeFaceStoredLinks432 (X.cx p) (X.cμ p) (X.cν p)⊆
        CO.closure (CO.owns (physicalParent L e.1,e.2))
    else ∅

theorem actualFirstFineOwnedRepairWeakFaces_mem432 (e:Link N.val)(p:F)
    (hND:X.fμ p≠X.fν p)
    (hFace:actualOriginalNativeFaceStoredLinks432 (X.fx p) (X.fμ p) (X.fν p)⊆
      CF.closure (CF.owns (actualNativeMidHalfRead432 N cutFine cutMid e).1) ∨
      actualOriginalNativeFaceStoredLinks432 (X.fx p) (X.fμ p) (X.fν p)⊆
      CF.closure (CF.owns (actualNativeMidHalfRead432 N cutFine cutMid e).2)):
    p∈actualFirstFineOwnedRepairWeakFaces432 N M X CF cutFine cutMid e:=by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hND,hFace⟩

theorem actualFirstCoarseOwnedRepairWeakFaces_crossing432 (e:Link N.val)
    (h:¬crosses L e.1 e.2):
    actualFirstCoarseOwnedRepairWeakFaces432 N M L X CO e=∅:=by
  simp [actualFirstCoarseOwnedRepairWeakFaces432,h]

theorem actualFirstCoarseOwnedRepairWeakFaces_mem432 (e:Link N.val)(p:C)
    (hCross:crosses L e.1 e.2)(hND:X.cμ p≠X.cν p)
    (hFace:actualOriginalNativeFaceStoredLinks432 (X.cx p) (X.cμ p) (X.cν p)⊆
      CO.closure (CO.owns (physicalParent L e.1,e.2))):
    p∈actualFirstCoarseOwnedRepairWeakFaces432 N M L X CO e:=by
  classical
  unfold actualFirstCoarseOwnedRepairWeakFaces432
  rw [if_pos hCross]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hND,hFace⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstFineOwnedRepairWeakFaces_mem432
#print axioms Step17Source.Occupied.Marked.actualFirstCoarseOwnedRepairWeakFaces_crossing432
