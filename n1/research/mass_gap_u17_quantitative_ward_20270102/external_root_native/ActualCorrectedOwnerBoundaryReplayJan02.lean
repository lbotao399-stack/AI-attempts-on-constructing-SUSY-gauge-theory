import OriginalActualGeneratedSeedGeometry851
import B7ActualOldGammaFullOwnerRoster432

/-! Cross-selected-subtype full H500 owner query on the fixed raw
physical seed keys. One boundary layer of potential neighboring
seeds is sufficient; no dependence on arbitrary outside ranks.
Source-only, pending actual native graph adapter. -/
namespace XuGap.ActualCorrectedOwnerBoundaryReplayJan02
open ActualGeneratedSeedGeometry851
noncomputable section
variable {S:Type}[Fintype S][DecidableEq S]

/-- Raw-key path in the actual induced selected-seed graph. -/
inductive ActualOwnerReachJan02 (adj:S→S→Prop)(selected:Finset S)(root:S):S→Prop
  | start : root∈selected→ActualOwnerReachJan02 adj selected root root
  | extend {x y:S}:ActualOwnerReachJan02 adj selected root x→y∈selected→adj x y→
      ActualOwnerReachJan02 adj selected root y

theorem actualOwnerReachSelectedJan02 {adj:S→S→Prop}{selected:Finset S}{root x:S}
    (h:ActualOwnerReachJan02 adj selected root x):x∈selected:=by
  cases h with
  | start h=>exact h
  | extend _ h _=>exact h

/-- Intrinsic owner label is its actual FINITE set of raw seed keys,
not a quotient element in a different selected Seed type. -/
def actualOwnerRawKeysJan02(adj:S→S→Prop)(selected:Finset S)(root:S):Finset S:=by
  classical exact Finset.univ.filter (ActualOwnerReachJan02 adj selected root)

theorem actualOwnerRawKeysMemJan02(adj:S→S→Prop)(selected:Finset S)(root x:S):
    x∈actualOwnerRawKeysJan02 adj selected root↔ActualOwnerReachJan02 adj selected root x:=by
  simp [actualOwnerRawKeysJan02]

/-- One exact boundary layer of all POTENTIAL neighbors, including
unselected physical labels; the stored yes/no decisions both count. -/
def actualOwnerBoundaryQueryJan02(adj:S→S→Prop)(C:Finset S):Finset S:=by
  classical exact C ∪ Finset.univ.filter (fun y=>∃x∈C,adj x y)

theorem actualOwnerBoundaryMemberJan02(adj:S→S→Prop)(C:Finset S)(x:S)
    (hx:x∈C):x∈actualOwnerBoundaryQueryJan02 adj C:=by
  classical exact Finset.mem_union_left _ hx

theorem actualOwnerBoundaryNeighborJan02(adj:S→S→Prop)(C:Finset S)(x y:S)
    (hx:x∈C)(h:adj x y):y∈actualOwnerBoundaryQueryJan02 adj C:=by
  classical
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,h⟩)

/-- Exact root reachability invariant. The other selected graph may
have arbitrary different seeds OUTSIDE this actual query. -/
theorem actualOwnerReachReplayJan02(adj:S→S→Prop)(A B:Finset S)(root:S)
    (hroot:root∈A)
    (h:∀x∈actualOwnerBoundaryQueryJan02 adj (actualOwnerRawKeysJan02 adj A root),
      x∈A↔x∈B)(x:S):
    ActualOwnerReachJan02 adj A root x↔ActualOwnerReachJan02 adj B root x:=by
  constructor
  · intro hx
    induction hx with
    | start hs=>
      exact .start ((h root (actualOwnerBoundaryMemberJan02 _ _ _
        ((actualOwnerRawKeysMemJan02 _ _ _ _).mpr (.start hroot)))).mp hs)
    | @extend y z hy hz hadj ih=>
      have hyC:y∈actualOwnerRawKeysJan02 adj A root:=
        (actualOwnerRawKeysMemJan02 _ _ _ _).mpr hy
      exact .extend ih ((h z (actualOwnerBoundaryNeighborJan02 _ _ _ _ hyC hadj)).mp hz) hadj
  · intro hx
    induction hx with
    | start _=>exact .start hroot
    | @extend y z hy hz hadj ih=>
      have hyC:y∈actualOwnerRawKeysJan02 adj A root:=
        (actualOwnerRawKeysMemJan02 _ _ _ _).mpr ih
      exact .extend ih ((h z (actualOwnerBoundaryNeighborJan02 _ _ _ _ hyC hadj)).mpr hz) hadj

theorem actualOwnerIntrinsicReplayJan02(adj:S→S→Prop)(A B:Finset S)(root:S)
    (hroot:root∈A)
    (h:∀x∈actualOwnerBoundaryQueryJan02 adj (actualOwnerRawKeysJan02 adj A root),
      x∈A↔x∈B):
    actualOwnerRawKeysJan02 adj A root=actualOwnerRawKeysJan02 adj B root:=by
  ext x
  simp only [actualOwnerRawKeysMemJan02]
  exact actualOwnerReachReplayJan02 _ _ _ _ hroot h _

variable {m:ℕ}[NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable (sites:S→Finset (NativeSite m))(r:ℝ)

/-- Literal adjacency of original mixedPackingGraph944 after erasing
only the selected-subtype proof. The original sites are fixed by
the raw seed physical geometry, not selected coefficients. -/
def actualPotentialFullOwnerAdjJan02(s t:S):Prop:=
  s≠t∧¬Disjoint (originalFullSeedHalo851 sites r s) (originalFullSeedHalo851 sites r t)

theorem actualPotentialOwnerAdjNearJan02(s t:S)(h:actualPotentialFullOwnerAdjJan02 sites r s t):
    ∃x∈sites s,∃y∈sites t,dist x y≤1000*r:=by
  classical
  have hh:=h.2
  rw [Finset.disjoint_left] at hh
  push_neg at hh
  obtain ⟨z,hzs,hzt⟩:=hh
  unfold originalFullSeedHalo851 at hzs hzt
  obtain ⟨x,hx,hs⟩:=(Finset.mem_filter.mp hzs).2
  obtain ⟨y,hy,ht⟩:=(Finset.mem_filter.mp hzt).2
  exact ⟨x,hx,y,hy,by linarith [dist_triangle x z y,dist_comm x z]⟩

/-- Concatenate actual raw-key walks: no outside seed or orientation
choice is introduced. -/
theorem actualOwnerReachTransJan02 {adj:S→S→Prop}{selected:Finset S}{x y z:S}
    (hxy:ActualOwnerReachJan02 adj selected x y)(hyz:ActualOwnerReachJan02 adj selected y z):
    ActualOwnerReachJan02 adj selected x z:=by
  induction hyz with
  | start _=>exact hxy
  | extend _ hmem hadj ih=>exact .extend ih hmem hadj

variable (selected:Finset S)
local notation "G"=>XuGap.mixedPackingGraph944
  (fun s:↥selected=>originalFullSeedHalo851 sites r s.val)

theorem actualPotentialOwnerSubtypeAdjJan02 (x y:↥selected):
    G.Adj x y↔actualPotentialFullOwnerAdjJan02 sites r x.val y.val:=by
  constructor
  · intro h
    exact ⟨fun he=>h.1 (Subtype.ext he),h.2⟩
  · intro h
    exact ⟨fun he=>h.1 (congrArg Subtype.val he),h.2⟩

/-- The actual selected-seed connected graph is the induced raw-key
adjacency. The raw path label neither loses nor inserts owners. -/
theorem actualPotentialOwnerWalkJan02 {x y:↥selected}(w:G.Walk x y):
    ActualOwnerReachJan02 (actualPotentialFullOwnerAdjJan02 sites r) selected x.val y.val:=by
  induction w with
  | nil=>exact .start x.property
  | @cons a b c hab w ih=>
    have h1:ActualOwnerReachJan02 (actualPotentialFullOwnerAdjJan02 sites r) selected a.val b.val:=
      .extend (.start a.property) b.property ((actualPotentialOwnerSubtypeAdjJan02 sites r selected a b).mp hab)
    exact actualOwnerReachTransJan02 h1 ih

theorem actualPotentialOwnerReachToSelectedJan02(x:↥selected){y:S}
    (h:ActualOwnerReachJan02 (actualPotentialFullOwnerAdjJan02 sites r) selected x.val y):
    G.Reachable x ⟨y,actualOwnerReachSelectedJan02 h⟩:=by
  induction h with
  | start _=>exact ⟨SimpleGraph.Walk.nil⟩
  | @extend a b ha hb hadj ih=>
    have he:G.Adj ⟨a,actualOwnerReachSelectedJan02 ha⟩ ⟨b,hb⟩:=
      (actualPotentialOwnerSubtypeAdjJan02 sites r selected _ _).mpr hadj
    exact ih.trans he.reachable

theorem actualPotentialOwnerReachEquivJan02(x y:↥selected):
    G.Reachable x y↔ActualOwnerReachJan02 (actualPotentialFullOwnerAdjJan02 sites r) selected x.val y.val:=by
  constructor
  · rintro ⟨w⟩
    exact actualPotentialOwnerWalkJan02 sites r selected w
  · intro h
    exact actualPotentialOwnerReachToSelectedJan02 sites r selected x h


end
end XuGap.ActualCorrectedOwnerBoundaryReplayJan02
