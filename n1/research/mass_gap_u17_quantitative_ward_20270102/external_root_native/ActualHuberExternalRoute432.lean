import ActualChronologicalWickRouteJoin432
import ExternalRootGraphCore

/-! Literal source-only attachment of ONE Huber scalar root to the original
actual chronological Wick augmented graph. The physical source builder must
supply the actual selected guard/window/read and carrier rosters; this file
does not fabricate those numeric or Borel records. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
open OriginalActualCompletePathMatrix948

structure ActualHuberReadRoster432 (N M : ℕ+) where
  faces : Finset (Face (N*2))
  orderedFaces : ∀ p ∈ faces, p.2.1 < p.2.2
  weight : Face (N*2) → ℝ
  weight_nonneg : ∀ p, 0 ≤ weight p
  weight_zero_outside : ∀ p ∉ faces, weight p = 0
  reads : List (ActualOutputDecoratedRead N M)
  carrierOutput : Finset (NativeSite M.val)

variable (N M : ℕ+) (L : ℕ) (cutN : Paper.Lattice N)

def actualHuberSourceSupport432 (S : ActualHuberReadRoster432 N M) :
    Finset (NativeSite M.val) :=
  S.faces.biUnion (firstFineIncident N M L cutN) ∪
    (S.reads.map (projectedDecoratedSupport N M L cutN)).foldr (· ∪ ·) ∅ ∪
    S.carrierOutput

theorem actualHuberSourceFace432 (S : ActualHuberReadRoster432 N M)
    (p : Face (N*2)) (hp : p ∈ S.faces) (x : NativeSite M.val)
    (hx : x ∈ firstFineIncident N M L cutN p) :
    x ∈ actualHuberSourceSupport432 N M L cutN S := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨p,hp,hx⟩))

theorem actualHuberDecoratedListMem432
    (rs : List (ActualOutputDecoratedRead N M))
    (r : ActualOutputDecoratedRead N M) (hr : r ∈ rs)
    (x : NativeSite M.val) (hx : x ∈ projectedDecoratedSupport N M L cutN r) :
    x ∈ (rs.map (projectedDecoratedSupport N M L cutN)).foldr (· ∪ ·) ∅ := by
  classical
  induction rs with
  | nil => simp at hr
  | cons a rs ih =>
      simp only [List.mem_cons] at hr
      simp only [List.map_cons, List.foldr_cons, Finset.mem_union]
      rcases hr with rfl | h
      · exact Or.inl hx
      · exact Or.inr (ih h)

theorem actualHuberDecoratedSource432 (S : ActualHuberReadRoster432 N M)
    (r : ActualOutputDecoratedRead N M) (hr : r ∈ S.reads)
    (x : NativeSite M.val) (hx : x ∈ projectedDecoratedSupport N M L cutN r) :
    x ∈ actualHuberSourceSupport432 N M L cutN S := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_union_right _
    (actualHuberDecoratedListMem432 N M L cutN S.reads r hr x hx))

theorem actualHuberFineRead432 (S : ActualHuberReadRoster432 N M)
    (r : ActualOutputDecoratedRead N M) (hr : r ∈ S.reads)
    (x : FSite N) (hx : x ∈ decoratedSupport N r.fine) :
    compoundNativeParent N M L cutN x ∈ actualHuberSourceSupport432 N M L cutN S :=
  actualHuberDecoratedSource432 N M L cutN S r hr _
    (actualProjectedFineReadMem N M L cutN r x hx)

theorem actualHuberNegativeRead432 (S : ActualHuberReadRoster432 N M)
    (r : ActualOutputDecoratedRead N M) (hr : r ∈ S.reads)
    (x : FSite N) (hx : x ∈ r.fine.negativeTests) :
    compoundNativeParent N M L cutN x ∈ actualHuberSourceSupport432 N M L cutN S :=
  actualHuberFineRead432 N M L cutN S r hr x (decorated_negative_mem N r.fine x hx)

theorem actualHuberWindowRead432 (S : ActualHuberReadRoster432 N M)
    (r : ActualOutputDecoratedRead N M) (hr : r ∈ S.reads)
    (x : FSite N) (hx : x ∈ r.fine.windowReads) :
    compoundNativeParent N M L cutN x ∈ actualHuberSourceSupport432 N M L cutN S := by
  apply actualHuberFineRead432 N M L cutN S r hr x
  simp [decoratedSupport,hx]

theorem actualHuberFrozenRead432 (S : ActualHuberReadRoster432 N M)
    (r : ActualOutputDecoratedRead N M) (hr : r ∈ S.reads)
    (x : FSite N) (hx : x ∈ r.fine.frozenReads) :
    compoundNativeParent N M L cutN x ∈ actualHuberSourceSupport432 N M L cutN S := by
  apply actualHuberFineRead432 N M L cutN S r hr x
  simp [decoratedSupport,hx]

theorem actualHuberCarrierRead432 (S : ActualHuberReadRoster432 N M)
    (x : NativeSite M.val) (hx : x ∈ S.carrierOutput) :
    x ∈ actualHuberSourceSupport432 N M L cutN S :=
  Finset.mem_union_right _ hx

variable {K Out : Type*} [Fintype K] [Fintype Out] [LinearOrder Out]
variable {n : ℕ} (key : Fin n ↪ K) (O : PathMatrix K Out) (C : PathMatrix K K)
variable (d : ∀i, ActualWickPhysicalChoice key O C i)
variable {V : Type*} [DecidableEq V] [Fintype V]
variable (origin : Fin n → Finset V)
variable (D : V → ActualOutputDecoratedRead N M)
variable (openRead : ∀i, OpenOccurrence key O i → ActualOutputDecoratedRead N M)
variable (pairRead : ∀i j, C.Path (key i) (key j) → ActualOutputDecoratedRead N M)

def actualHuberAugmentedWickGraph432 (S : ActualHuberReadRoster432 N M) :
    SimpleGraph (Option (V ⊕ Fin n)) :=
  externalRootGraph
    (actualWickAugmentedSupport key O C d origin N M L cutN D openRead pairRead)
    (actualHuberSourceSupport432 N M L cutN S)

theorem actualHuberOldRouteAdj432 (S : ActualHuberReadRoster432 N M)
    (v w : V ⊕ Fin n) :
    (actualHuberAugmentedWickGraph432 N M L cutN key O C d origin D openRead pairRead S).Adj
      (some v) (some w) ↔
    (actualWickAugmentedGraph key O C d origin N M L cutN D openRead pairRead).Adj v w :=
  externalRootOldAdj _ _ v w

theorem actualHuberSharedRootRead432 (S : ActualHuberReadRoster432 N M)
    (v : V ⊕ Fin n) (x : NativeSite M.val)
    (hx : x ∈ actualHuberSourceSupport432 N M L cutN S)
    (hy : x ∈ actualWickAugmentedSupport key O C d origin N M L cutN D openRead pairRead v) :
    (actualHuberAugmentedWickGraph432 N M L cutN key O C d origin D openRead pairRead S).Reachable
      none (some v) :=
  externalRootHit _ _ v x hx hy

theorem actualHuberOldReachable432 (S : ActualHuberReadRoster432 N M)
    (v w : V ⊕ Fin n)
    (h : (actualWickAugmentedGraph key O C d origin N M L cutN D openRead pairRead).Reachable v w) :
    (actualHuberAugmentedWickGraph432 N M L cutN key O C d origin D openRead pairRead S).Reachable
      (some v) (some w) :=
  externalRootOldReachable _ _ h

theorem actualHuberDisconnectedRead432 (S : ActualHuberReadRoster432 N M)
    (v : V ⊕ Fin n)
    (h : ¬ (actualHuberAugmentedWickGraph432 N M L cutN key O C d origin D openRead pairRead S).Reachable
      none (some v)) :
    Disjoint (actualHuberSourceSupport432 N M L cutN S)
      (actualWickAugmentedSupport key O C d origin N M L cutN D openRead pairRead v) :=
  externalRootNotJoinedDisjoint _ _ v h

theorem actualHuberCrossRead432 (S : ActualHuberReadRoster432 N M)
    (v w : V ⊕ Fin n)
    (hv : (actualHuberAugmentedWickGraph432 N M L cutN key O C d origin D openRead pairRead S).Reachable
      none (some v))
    (hw : ¬ (actualHuberAugmentedWickGraph432 N M L cutN key O C d origin D openRead pairRead S).Reachable
      none (some w)) :
    Disjoint
      (actualWickAugmentedSupport key O C d origin N M L cutN D openRead pairRead v)
      (actualWickAugmentedSupport key O C d origin N M L cutN D openRead pairRead w) :=
  externalRootCrossDisjoint _ _ v w hv hw

end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualHuberSourceFace432
#print axioms Step17Source.Occupied.Marked.actualHuberNegativeRead432
#print axioms Step17Source.Occupied.Marked.actualHuberWindowRead432
#print axioms Step17Source.Occupied.Marked.actualHuberFrozenRead432
#print axioms Step17Source.Occupied.Marked.actualHuberOldRouteAdj432
#print axioms Step17Source.Occupied.Marked.actualHuberSharedRootRead432
#print axioms Step17Source.Occupied.Marked.actualHuberOldReachable432
#print axioms Step17Source.Occupied.Marked.actualHuberDisconnectedRead432
#print axioms Step17Source.Occupied.Marked.actualHuberCrossRead432
