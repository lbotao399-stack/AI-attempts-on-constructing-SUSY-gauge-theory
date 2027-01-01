import SectorGap.CutoffBounds

/-!
# A family test with no limiting calibration data

The first period and the complex estimates are unchanged. All
charge and trace witnesses live on finite right endpoint grids.
-/

noncomputable section
open LatticeGap LatticeDag.Energy
namespace SectorGap.FiniteCell
open ZeroGrid BareRunning.Schedule

def Inputs (s : BareRunning.Schedule) : Prop :=
  ∃ L : Listing s.drive, L.Count ∧ L.Relative ∧ L.Small 1 ∧ StripTwist L ∧ Samples L

theorem Inputs.estimates {s : BareRunning.Schedule} (h : Inputs s) (f : FluxNonneg) :
    ZeroGrid.Inputs s.drive 1 1 s.cost := by
  obtain ⟨L,c,r,l,w,t⟩ := h
  have tw := (strip_iff L c r).mp w
  exact extend_bounds L c r l tw (t.growth r l tw) (t.sign r) f

end SectorGap.FiniteCell

#print axioms SectorGap.FiniteCell.Inputs.estimates
