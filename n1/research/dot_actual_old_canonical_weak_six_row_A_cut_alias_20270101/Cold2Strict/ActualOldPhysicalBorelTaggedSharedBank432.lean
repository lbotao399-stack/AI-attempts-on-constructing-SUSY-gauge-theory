import ActualOldPhysicalBorelSharedBank432

/-! Literal old actual shared frame table, assembled on the existing
finite geometry-tag strata. A measurable copied physical field and
the actual Borel tag fibers suffice. No measurable local gauge is needed,
no reweighting and no new tag selection. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851
open scoped BigOperators
open Set
noncomputable section
variable (N M:ℕ+)(L J:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {K Ω:Type}[Fintype K][MeasurableSpace Ω]
variable (T:K→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
variable (hL:0<L)(hNM:N.val=L*M.val)
variable (tag:Ω→K)(U:Ω→Config N.val)

def actualOldPhysicalBorelTaggedSharedRead432(x:Ω):Site M.val→FrameVec I:=
  actualOldPhysicalBorelSharedRead432 N M L J (T (tag x)) hL hNM (U x)

theorem actualOldPhysicalBorelTaggedSharedReadMeasurable432(hU:Measurable U)
    (hTag:∀k:K,MeasurableSet {x:Ω|tag x=k}):
    Measurable (actualOldPhysicalBorelTaggedSharedRead432 N M L J T hL hNM tag U):=by
  intro s hs
  have he:(actualOldPhysicalBorelTaggedSharedRead432 N M L J T hL hNM tag U) ⁻¹' s=
      ⋃k:K,{x:Ω|tag x=k} ∩
      (fun x:Ω=>actualOldPhysicalBorelSharedRead432 N M L J (T k) hL hNM (U x)) ⁻¹' s:=by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_setOf_eq]
    constructor
    · intro hx
      exact ⟨tag x,rfl,hx⟩
    · rintro ⟨k,hk,hx⟩
      simpa only [actualOldPhysicalBorelTaggedSharedRead432,hk] using hx
  rw [he]
  exact MeasurableSet.iUnion (fun k=>(hTag k).inter
    (((actualOldPhysicalBorelSharedReadMeasurable432 N M L J (T k) hL hNM).comp hU) hs))

theorem actualOldPhysicalBorelTaggedSharedStationary432(x:Ω)(y:Site M.val):
    actualFrameY (U x)
      (actualOrderedFrameTable (fineCenter L hL hNM y) (T (tag x)).lift ((T (tag x)).order y))
      0 (actualOldPhysicalBorelTaggedSharedRead432 N M L J T hL hNM tag U x y)=0:=
  actualOldPhysicalBorelSharedStationary432 N M L J (T (tag x)) hL hNM (U x) y
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalBorelTaggedSharedReadMeasurable432
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalBorelTaggedSharedStationary432
