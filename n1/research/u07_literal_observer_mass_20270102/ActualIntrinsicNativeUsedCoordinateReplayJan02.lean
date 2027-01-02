import ActualIntrinsicTracePhysicalChartJan02
import ActualEmittedCrossTraceGaussianJan02

/-! Exact literal physical Used coordinate range for the
actual native active subtype on two canonical local primary
completions. Original component uses raw plus explicit Z;
do not infer colour saturation unless the actual source
already supplied all three colors. Actual fixed midpoint
patches and local active membership then give the common
physical windows for original normalized Gaussian replay. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
noncomputable section
variable {N M:ℕ+}{Seed Seed':Type}[Fintype Seed][Fintype Seed']
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (L:ℕ)(r:ℝ)
variable (sites:Seed→Finset (NativeSite M.val))(sites':Seed'→Finset (NativeSite M.val))
variable (tree tree':Link N.val→Bool)
local notation "G"=>Link N.val×Fin 3
local notation "I"=>ActualOldOrdinaryActiveCol432 N M L sites r tree
local notation "J"=>ActualOldOrdinaryActiveCol432 N M L sites' r tree'
local instance : DecidableEq I:=Classical.decEq _
local instance : DecidableEq J:=Classical.decEq _
local notation "w"=>actualOldOrdinaryNativeWindows432 N M L sites r tree
local notation "v"=>actualOldOrdinaryNativeWindows432 N M L sites' r tree'
variable (raw:Finset (Link N.val))(colored:Finset G)
def actualIntrinsicNativeZJan02:Finset I:=by
  classical exact Finset.univ.filter fun i=>w.loc i∈colored
def actualIntrinsicNativeZ'Jan02:Finset J:=by
  classical exact Finset.univ.filter fun i=>v.loc i∈colored
local notation "Z"=>actualIntrinsicNativeZJan02 L r sites tree colored
local notation "Z'"=>actualIntrinsicNativeZ'Jan02 L r sites' tree' colored
local notation "U"=>actualOldComponentCoordinates432 w raw Z
local notation "U'"=>actualOldComponentCoordinates432 v raw Z'
local notation "W"=>actualUsedCoordinateWindow w U
local notation "V"=>actualUsedCoordinateWindow v U'

/-- Actual original unsaturated Used image, no active
coordinate lost or unrelated active coordinate included. -/
theorem actualIntrinsicNativeUsedRangeJan02(x:G):
    x∈Set.range W.loc↔actualActiveLink sites L r tree x.1=true∧
      (x.1∈raw∨x∈colored):=by
  classical
  constructor
  · rintro ⟨i,rfl⟩
    let a:=i.val
    have ha:actualActiveLink sites L r tree (w.loc a).1=true:=by
      simpa [actualOldOrdinaryNativeWindows432,actualOldOrdinaryActiveCols432] using a.property
    refine ⟨ha,?_⟩
    rcases Finset.mem_union.mp i.property with h|h
    · exact Or.inl ((actualOldUsedCoordinates_mem432 w raw a).mp h)
    · exact Or.inr (by simpa [actualIntrinsicNativeZJan02] using h)
  · rintro ⟨ha,h⟩
    let a:I:=⟨x,by simp [actualOldOrdinaryActiveCols432,ha]⟩
    have hloc:w.loc a=x:=rfl
    have haU:a∈U:=by
      rcases h with h|h
      · exact Finset.mem_union_left _ ((actualOldUsedCoordinates_mem432 w raw a).mpr (by simpa [hloc] using h))
      · exact Finset.mem_union_right _ (by simpa [actualIntrinsicNativeZJan02,hloc] using h)
    exact ⟨⟨a,haU⟩,rfl⟩

theorem actualIntrinsicNativeUsedRange'Jan02(x:G):
    x∈Set.range V.loc↔actualActiveLink sites' L r tree' x.1=true∧
      (x.1∈raw∨x∈colored):=
  actualIntrinsicNativeUsedRangeJan02 L r sites' tree' raw colored x

/-- The exact native physical Used range is the same after
local selected-seed and parent tree-tag replay at every true
raw or explicit endpoint link. This is derived, not an
independent equality of coordinate cardinalities. -/
variable (ha:∀e∈raw∪colored.image Prod.fst,
    actualActiveLink sites L r tree e=actualActiveLink sites' L r tree' e)
theorem actualIntrinsicNativeUsedRangeReplayJan02:
    Set.range W.loc=Set.range V.loc:=by
  ext x
  rw [actualIntrinsicNativeUsedRangeJan02 L r sites tree raw colored,
    actualIntrinsicNativeUsedRange'Jan02 L r sites' tree' raw colored]
  by_cases hx:x.1∈raw∨x∈colored
  · have he:x.1∈raw∪colored.image Prod.fst:=by
      rcases hx with hx|hx
      · exact Finset.mem_union_left _ hx
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
    simp [hx,ha x.1 he]
  · simp [hx]

/-- Actual original one physical location equivalence and
true midpoint patches, on the exact Used subsets of the
two original native windows. -/
def actualIntrinsicNativeUsedEquivJan02:U≃U':=
  actualCrossTraceCoordinateEquivJan02 W V
    (actualIntrinsicNativeUsedRangeReplayJan02 L r sites sites' tree tree' raw colored ha)
local notation "eqv"=>actualIntrinsicNativeUsedEquivJan02 L r sites sites' tree tree' raw colored ha

theorem actualIntrinsicNativeUsedPatchReplayJan02(i:U):
    W.patch i=V.patch (eqv i):=by
  have hloc:=actualCrossTraceCoordinateAtJan02 W V
    (actualIntrinsicNativeUsedRangeReplayJan02 L r sites sites' tree tree' raw colored ha) i
  change actualOldOrdinaryMidpointWindow432 N (actualOldOrdinaryWindowRadius432 L r) (W.loc i).1=
    actualOldOrdinaryMidpointWindow432 N (actualOldOrdinaryWindowRadius432 L r) (V.loc (eqv i)).1
  rw [hloc]

/-- The complete own-window active-membership replay is
needed in addition to equivalence of sampled coordinates.
It follows from the actual prior/window mask-query registry
on every physical patch link, not from the sampled set alone. -/
theorem actualIntrinsicNativeUsedPatchActiveReplayJan02
    (hp:∀i:U,∀x∈W.patch i,
      actualActiveLink sites L r tree x.1=actualActiveLink sites' L r tree' x.1)
    (i:U)(x:G)(hx:x∈W.patch i):
    x∈W.active↔x∈V.active:=by
  change x∈actualOldOrdinaryActiveCols432 N M L sites r tree↔
    x∈actualOldOrdinaryActiveCols432 N M L sites' r tree'
  simp [actualOldOrdinaryActiveCols432,hp i x hx]

end
end Step17Source.Occupied.Marked
