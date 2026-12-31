import ActualOldRareBranchGaussianInjection432
import B7ActualOldOrdinaryNativeWindows432

/-! Literal whole-color active-coordinate source for old
ordinary reverse chart. The actual active predicate is on
stored link, not an individual color; original w.loc is
the subtype embedding. Thus a single live active color
implies all three exist BEFORE sampling Z. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
noncomputable section
variable (N M:ℕ+)(L:ℕ)(r:ℝ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed RR:Type}[Fintype Seed][Fintype RR]
variable (sites:Seed→Finset (NativeSite M.val))(tree:Link N.val→Bool)
local notation "I"=>ActualOldOrdinaryActiveCol432 N M L sites r tree
local notation "W"=>actualOldOrdinaryNativeWindows432 N M L sites r tree

theorem actualOldOrdinaryNativeAllColors432(e:Link N.val)
    (he:∃i:I,(W.loc i).1=e)(c:Fin 3):
    ∃i:I,W.loc i=(e,c):=by
  obtain ⟨i,hi⟩:=he
  have ha:actualActiveLink sites L r tree e=true:=by
    change i.val.1=e at hi
    simpa [actualOldOrdinaryActiveCols432,hi] using i.property
  let j:I:=⟨(e,c),by simp [actualOldOrdinaryActiveCols432,ha]⟩
  exact ⟨j,rfl⟩

variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (hW:A.w=W)
theorem actualOldOrdinaryHeldAllColors432(e:Link N.val)
    (he:∃i:I,(A.w.loc i).1=e)(c:Fin 3):
    ∃i:I,A.w.loc i=(e,c):=by
  rw [hW] at he ⊢
  exact actualOldOrdinaryNativeAllColors432 N M L r sites tree e he c

end Step17Source.Occupied.Marked
