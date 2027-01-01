import ActualOldNativeGaussianPhysicalCounts432
import ActualOldNativeFiniteColorVolumeCurry432
/-! Exact original active-coordinate roster and link-by-link
three-color regroup, preserving the very same Lebesgue measure.
Physical active color is a subtype of original stored link×Fin3. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
 XuGap.ActualFiniteSU2OverlapU01 XuGap.Sprint19
open MeasureTheory
open scoped BigOperators
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance b1ActColorVolN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1ActColorVolM : NeZero M.val:=⟨M.ne_zero⟩
local instance b1ActColorVolMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed:Type}[Fintype Seed](sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
abbrev NativeActiveLinkSlot432:Type:={e:Link N.val//e∈actualOldNativeActiveLinks432 N M L sites r tree}
def actualOldNativeActiveColorEquiv432:
    ActualOldOrdinaryActiveCol432 N M L sites r tree≃NativeActiveLinkSlot432 N M L sites r tree×Fin 3 where
  toFun q:=(⟨q.val.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp q.property).2⟩⟩,q.val.2)
  invFun p:=⟨(p.1.val,p.2),Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp p.1.property).2⟩⟩
  left_inv q:=by apply Subtype.ext; rfl
  right_inv p:=by apply Prod.ext <;> rfl
def actualOldNativeActiveColorCurry432:
    (ActualOldOrdinaryActiveCol432 N M L sites r tree→ℝ)≃ᵐ
      (NativeActiveLinkSlot432 N M L sites r tree→Fin 3→ℝ):=
  (MeasurableEquiv.piCongrLeft (fun _=>ℝ) (actualOldNativeActiveColorEquiv432 N M L sites r tree)).trans
      (MeasurableEquiv.curry _ _ _)
theorem actualOldNativeActiveColorVolume432:
    MeasurePreserving (actualOldNativeActiveColorCurry432 N M L sites r tree) volume volume:=by
  exact actualOldNativeFiniteColorVolumeCurry432.comp
    (volume_measurePreserving_piCongrLeft (fun _=>ℝ) (actualOldNativeActiveColorEquiv432 N M L sites r tree))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeActiveColorEquiv432
#print axioms Step17Source.Occupied.Marked.actualOldNativeActiveColorVolume432
