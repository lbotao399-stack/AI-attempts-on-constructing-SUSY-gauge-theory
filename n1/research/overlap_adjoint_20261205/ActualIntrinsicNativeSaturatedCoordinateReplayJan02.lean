import ActualIntrinsicNativeUsedCoordinateReplayJan02

/-! Actual trace-specific saturated coordinate support on the
same physical active link space. Do not replace actual explicit
colored metadata by a new physical label roster; saturation is
only the original sampling/chart coordinate closure. -/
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
private def nativeReplayZ1:Finset I:=by
  classical exact Finset.univ.filter fun i=>w.loc i∈colored
private def nativeReplayZ2:Finset J:=by
  classical exact Finset.univ.filter fun i=>v.loc i∈colored
local notation "Z"=>nativeReplayZ1 L r sites tree colored
local notation "Z'"=>nativeReplayZ2 L r sites' tree' colored

local notation "S1"=>actualOldUsedColorSaturated432 w raw Z
local notation "S2"=>actualOldUsedColorSaturated432 v raw Z'
local notation "W"=>actualUsedCoordinateWindow w S1
local notation "V"=>actualUsedCoordinateWindow v S2

theorem actualIntrinsicNativeSaturatedRangeJan02(x:G):
    x∈Set.range W.loc↔actualActiveLink sites L r tree x.1=true∧
      (x.1∈raw∨x.1∈colored.image Prod.fst):=by
  classical
  constructor
  · rintro ⟨i,rfl⟩
    let a:=i.val
    have ha:actualActiveLink sites L r tree (w.loc a).1=true:=by
      simpa [actualOldOrdinaryNativeWindows432,actualOldOrdinaryActiveCols432] using a.property
    refine ⟨ha,?_⟩
    rcases (actualOldUsedColorSaturationMem432 w raw Z a).mp i.property with h|h
    · exact Or.inl h
    · obtain ⟨j,hj,he⟩:=h
      have hj':w.loc j∈colored:=by simpa [nativeReplayZ1] using hj
      exact Or.inr (Finset.mem_image.mpr ⟨w.loc j,hj',he⟩)
  · rintro ⟨ha,h⟩
    let a:I:=⟨x,by simp [actualOldOrdinaryActiveCols432,ha]⟩
    have hloc:w.loc a=x:=rfl
    have haU:a∈S1:=by
      apply (actualOldUsedColorSaturationMem432 w raw Z a).mpr
      rcases h with h|h
      · exact Or.inl (by simpa [hloc] using h)
      · obtain ⟨z,hz,he⟩:=Finset.mem_image.mp h
        let j:I:=⟨z,by simp [actualOldOrdinaryActiveCols432,he,ha]⟩
        have hj:w.loc j=z:=rfl
        exact Or.inr ⟨j,by simpa [nativeReplayZ1,hj] using hz,by simpa [hloc,hj] using he⟩
    exact ⟨⟨a,haU⟩,rfl⟩

theorem actualIntrinsicNativeSaturatedRange'Jan02(x:G):
    x∈Set.range V.loc↔actualActiveLink sites' L r tree' x.1=true∧
      (x.1∈raw∨x.1∈colored.image Prod.fst):=
  actualIntrinsicNativeSaturatedRangeJan02 L r sites' tree' raw colored x

variable (ha:∀e∈raw∪colored.image Prod.fst,
  actualActiveLink sites L r tree e=actualActiveLink sites' L r tree' e)
theorem actualIntrinsicNativeSaturatedRangeReplayJan02:
    Set.range W.loc=Set.range V.loc:=by
  ext x
  rw [actualIntrinsicNativeSaturatedRangeJan02 L r sites tree raw colored,
    actualIntrinsicNativeSaturatedRange'Jan02 L r sites' tree' raw colored]
  by_cases h:x.1∈raw∨x.1∈colored.image Prod.fst
  · simp [h,ha x.1 (Finset.mem_union.mpr h)]
  · simp [h]

def actualIntrinsicNativeSaturatedEquivJan02:S1≃S2:=
  actualCrossTraceCoordinateEquivJan02 W V
    (actualIntrinsicNativeSaturatedRangeReplayJan02 L r sites sites' tree tree' raw colored ha)

theorem actualIntrinsicNativeSaturatedPatchReplayJan02(i:S1):
    W.patch i=V.patch (actualIntrinsicNativeSaturatedEquivJan02 L r sites sites' tree tree' raw colored ha i):=by
  have hloc:=actualCrossTraceCoordinateAtJan02 W V
    (actualIntrinsicNativeSaturatedRangeReplayJan02 L r sites sites' tree tree' raw colored ha) i
  change actualOldOrdinaryMidpointWindow432 N (actualOldOrdinaryWindowRadius432 L r) (W.loc i).1=
    actualOldOrdinaryMidpointWindow432 N (actualOldOrdinaryWindowRadius432 L r)
      (V.loc (actualIntrinsicNativeSaturatedEquivJan02 L r sites sites' tree tree' raw colored ha i)).1
  rw [hloc]
end
end Step17Source.Occupied.Marked
