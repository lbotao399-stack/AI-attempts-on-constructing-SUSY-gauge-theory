import SectorGap.WindowExact
import SectorGap.BufferSelect

/-!
# An equivalent family test with no energy or current data

We also allow a calibrated panel in place of a ratio measurement.
The raw endpoint criterion has no current, norm budget, or estimate
on the growth of the energy, even as an intermediate requirement.
-/

noncomputable section
open Set Filter MeasureTheory LatticeGap LatticeDag
namespace SectorGap.RatioTest
open ZeroGrid BareRunning BareRunning.Schedule

def Inputs (s : Schedule) : Prop :=
  ∃ L : Listing s.buffer.drive, L.Count ∧ L.Relative ∧ L.Small 1 ∧ StripTwist L ∧ Endpoints L

def WithPanels (s : Schedule) : Prop :=
  ∃ L : Listing s.buffer.drive, L.Count ∧ L.Relative ∧ L.Small 1 ∧ StripTwist L ∧ Mixed L

variable {s : Schedule}

theorem interchangeable : WithPanels s ↔ Inputs s := by
  constructor
  · rintro ⟨L,c,r,l,w,t⟩
    exact ⟨L,c,r,l,w,(mixed_iff r).mp t⟩
  rintro ⟨L,c,r,l,w,t⟩
  exact ⟨L,c,r,l,w,t.mixed⟩

theorem choose (g : Inputs s) :
    ∃ (c : ℕ → ℕ) (hc : StrictMono c),
      ∀ᵐ x ∂volume.restrict (Energy.cut s.family s.cost_pos s.fits).I,
      ∃ (p : ℕ → ℕ) (hp : StrictMono p),
        Energy.Choice ((s.family.tr x).sub p c hp hc) ∧
        Subtraction.EveryLower s.family s.drive.R x p c hp hc := by
  obtain ⟨L,d,r,l,w,t⟩ := g
  exact selected L d r l w ((endpoints_iff r).mp t)

end SectorGap.RatioTest

#print axioms SectorGap.RatioTest.interchangeable
#print axioms SectorGap.RatioTest.choose
