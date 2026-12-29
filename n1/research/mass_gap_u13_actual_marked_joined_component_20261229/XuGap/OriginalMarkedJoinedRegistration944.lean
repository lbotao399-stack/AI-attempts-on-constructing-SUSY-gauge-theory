import XuGap.OriginalActualJoinedCovariance944
import XuGap.OriginalMixedPackingComponents944
import Mathlib.Data.Finset.Union

/-! Actual (11.9) complete joined-support roster specialized to marked
labels and the literal #1589 selected column windows. All hard tests,
comparison paths and reference-tag queries belong to the supplied
physical support. External fixed V flag read only is excluded, as
in original Lemma 11.1. This does not prove the coefficient envelope. -/
noncomputable section
namespace XuGap.MagneticGrid
open Matrix Finset
open XuGap.Sprint19
variable {I G R V C Label:Type} [DecidableEq G]

/-- One physical factor's full arguments. A marked scalar retains
its parent sites even after erasure of all field arguments. -/
structure OriginalJoinedFactor944 (G Label:Type*) where
  numerical : Finset G
  paths : Finset G
  hardQueries : Finset G
  tagQueries : Finset G
  scalarParents : Finset G
  labels : Finset Label

def OriginalJoinedFactor944.complete (a:OriginalJoinedFactor944 G Label):Finset G :=
  a.numerical∪a.paths∪a.hardQueries∪a.tagQueries∪a.scalarParents

variable [Fintype V] [DecidableEq C]

def originalJoinedBlockSupport944 (s:V→Finset G) (p:V→C) (c:C):Finset G :=
  (Finset.univ.filter (fun v=>p v=c)).biUnion s

theorem originalJoinedBlockSupportRead944 (s:V→Finset G) (p:V→C) (c:C) (x:G):
    x∈originalJoinedBlockSupport944 s p c ↔ x∈mixedPackingBlock944 s p c:=by
  simp [originalJoinedBlockSupport944,mixedPackingBlock944]

theorem originalJoinedBlockSite944 (s:V→Finset G) (p:V→C) (v:V):
    s v⊆originalJoinedBlockSupport944 s p (p v):=by
  intro x hx
  apply (originalJoinedBlockSupportRead944 s p _ _).mpr
  exact ⟨v,rfl,hx⟩

theorem originalJoinedBlockDisjoint944 (s:V→Finset G) (p:V→C)
    (hp:∀ v w,p v=p w ↔ (mixedPackingGraph944 s).Reachable v w):
    ∀ c d,c≠d→Disjoint (originalJoinedBlockSupport944 s p c) (originalJoinedBlockSupport944 s p d):=by
  intro c d h
  have H:=mixedActualComponentsDisjoint944 s p hp h
  rw [Finset.disjoint_left]
  intro x hx hy
  exact (Set.disjoint_left.mp H) ((originalJoinedBlockSupportRead944 s p c x).mp hx)
    ((originalJoinedBlockSupportRead944 s p d x).mp hy)

/-- Same original selected windows belong to a unique complete
component containing the physical factor that reads them. -/
def originalJoinedMarkedWindow944 (w:Windows I G)
    (a:V→OriginalJoinedFactor944 G Label) (p:V→C)
    (hp:∀ v u,p v=p u ↔
      (mixedPackingGraph944 (fun v=>(a v).complete)).Reachable v u)
    (owner:I→V) (hW:∀ i,w.patch i⊆(a (owner i)).numerical):
    OriginalJoinedWindowSupport944 w C where
  component i:=p (owner i)
  support:=originalJoinedBlockSupport944 (fun v=>(a v).complete) p
  window i:=by
    intro x hx
    apply (originalJoinedBlockSupportRead944 (fun v=>(a v).complete) p (p (owner i)) x).mpr
    exact ⟨owner i,rfl,by simp [OriginalJoinedFactor944.complete,hW i hx]⟩
  separated:=originalJoinedBlockDisjoint944 _ p hp

variable [Fintype R]

theorem originalJoinedMarkedCovariance944 (w:Windows I G) (A:Rows G R)
    (a:V→OriginalJoinedFactor944 G Label) (p:V→C)
    (hp:∀ v u,p v=p u ↔
      (mixedPackingGraph944 (fun v=>(a v).complete)).Reachable v u)
    (owner:I→V) (hW:∀ i,w.patch i⊆(a (owner i)).numerical)
    (i j:I) (h:p (owner i)≠p (owner j)):
    w.cov A i j=0:=by
  exact originalActualJoinedCovarianceZero944 w
    (originalJoinedMarkedWindow944 w a p hp owner hW) A i j h

/-- A parent site of either label of the joined component survives
in its support before scalar extraction, independently of other
ordinary and auxiliary labels. -/

theorem originalJoinedMarkedParent944
    (a:V→OriginalJoinedFactor944 G Label) (p:V→C)
    (parent:Label→G)
    (hPar:∀ v l,l∈(a v).labels→parent l∈(a v).scalarParents)
    (c:C) (v:V) (l:Label) (hv:p v=c) (hl:l∈(a v).labels):
    parent l∈originalJoinedBlockSupport944 (fun v=>(a v).complete) p c:=by
  apply (originalJoinedBlockSupportRead944 _ p _ _).mpr
  exact ⟨v,hv,by simp [OriginalJoinedFactor944.complete,hPar v l hl]⟩

omit [Fintype V] [DecidableEq C] in
/-- Every selected decision-influencer meets the component complete
support at a retained query; hence no outside factor may alter
that decision during assembly. -/

theorem originalJoinedMarkedQueryOwner944
    (a:V→OriginalJoinedFactor944 G Label) (p:V→C)
    (hp:∀ v u,p v=p u ↔
      (mixedPackingGraph944 (fun v=>(a v).complete)).Reachable v u)
    (v u:V) (x:G) (hv:x∈(a v).hardQueries) (hu:x∈(a u).complete):
    p v=p u:=by
  by_cases he:v=u
  · simp [he]
  apply (hp v u).mpr
  have H:(mixedPackingGraph944 (fun v=>(a v).complete)).Adj v u:=by
    refine ⟨he,?_⟩
    intro hd
    exact (Finset.disjoint_left.mp hd) (show x∈(a v).complete from by
      simp [OriginalJoinedFactor944.complete,hv]) hu
  exact H.reachable

#print axioms originalJoinedBlockSupportRead944
#print axioms originalJoinedBlockSite944
#print axioms originalJoinedBlockDisjoint944
#print axioms originalJoinedMarkedCovariance944
#print axioms originalJoinedMarkedParent944
#print axioms originalJoinedMarkedQueryOwner944
end XuGap.MagneticGrid
