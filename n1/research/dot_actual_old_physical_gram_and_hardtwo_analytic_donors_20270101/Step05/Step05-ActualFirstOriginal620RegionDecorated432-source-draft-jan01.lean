import Step05ActualFirstOriginalDecoratedSupportReentry432
import Step05ActualMIDChangedRegionH500Owner432

/-! Original §99.4(3) permitted full 620r region about all actual
projected extended-factor positions before graph construction.
Keep the true underlying fine numerical/guard reads unchanged. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.NativeSchwartz XuGap.ActualGeneratedSeedGeometry851
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

def actualFirst620Region432 (r:ℝ)(P:Finset (NativeSite M.val)):
    Finset (NativeSite M.val):=by
  classical
  exact Finset.univ.filter fun y=>∃x∈P,dist x y≤620*r

def actualFirstOriginal620RegionDecorated432 (L:ℕ)(cutN:Paper.Lattice N)
    (r:ℝ)(D:ActualOutputDecoratedRead N M):ActualOutputDecoratedRead N M:=by
  classical
  exact {D with output:=D.output∪actualFirst620Region432 r
    (projectedDecoratedSupport N M L cutN D)}

theorem actualFirstOriginal620RegionFine432 (L:ℕ)(cutN:Paper.Lattice N)
    (r:ℝ)(D:ActualOutputDecoratedRead N M):
    (actualFirstOriginal620RegionDecorated432 L cutN r D).fine=D.fine:=rfl

theorem actualFirstOriginal620RegionRetained432 (L:ℕ)(cutN:Paper.Lattice N)
    (r:ℝ)(D:ActualOutputDecoratedRead N M):
    projectedDecoratedSupport N M L cutN D⊆projectedDecoratedSupport N M L cutN
      (actualFirstOriginal620RegionDecorated432 L cutN r D):=by
  classical
  intro y hy
  unfold projectedDecoratedSupport at *
  simp only [actualFirstOriginal620RegionDecorated432]
  rcases Finset.mem_union.mp hy with h|h
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)

theorem actualFirstOriginal620RegionQuery432 (L:ℕ)(cutN:Paper.Lattice N)
    (r:ℝ)(D:ActualOutputDecoratedRead N M)(x y:NativeSite M.val)
    (hx:x∈projectedDecoratedSupport N M L cutN D)(hy:dist x y≤620*r):
    y∈projectedDecoratedSupport N M L cutN
      (actualFirstOriginal620RegionDecorated432 L cutN r D):=by
  classical
  apply actualProjectedOutputReadMem N M L cutN
  unfold actualFirstOriginal620RegionDecorated432
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,hy⟩)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstOriginal620RegionQuery432
