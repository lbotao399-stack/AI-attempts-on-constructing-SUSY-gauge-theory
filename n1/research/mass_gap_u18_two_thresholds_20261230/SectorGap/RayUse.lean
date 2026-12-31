import SectorGap.RaySteps
import SectorGap.RayProbe
import SectorGap.RayWords
import SectorGap.ZeroLift

/-!
# Both uses of the same mixed matrix

Transport the selected subgrid to the exact mass-zero prescription.
The scalar law of the labels comes from the chiral identities, which
are available before deriving nonvanishing of the anomaly.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open LatticeDag LatticeDag.FieldNodes

variable {P : Programme} {E : Euclid P} {tr : Trajectory} {R : Renormalization tr} {n : Names}

theorem Ray.running (h : Ray R n) (same : Agrees P.R R) (l : LatticeFacts P E) :
    ∀ s, Nonempty (Point.Steps (Profiles.evaluate (E.G s))) := by
  intro s
  obtain ⟨V,L,valid,_,_,_,t⟩ := h.extract (same.equiv s) (l.points s)
  exact t.steps valid (l.trans s)

theorem Ray.probe (h : Ray R n) (same : Agrees P.R R) (l : LatticeFacts P E)
    (c : ClosedLeaves) (chosen : Chosen P E) (nm : Named P n)
    (zero : ∀ s, EnergyZero (P.limit s).T) (ch : Charges.ChiralLabels P) :
    Probe.Paths P.R n := by
  intro s
  obtain ⟨V,L,_,left,right,nz,t⟩ := h.extract (same.equiv s) (l.points s)
  obtain ⟨f,g,o,slow⟩ := t.scalar Recon.Smooth.exists_turn (l.points s)
    (built l c chosen s) (l.trans s) (l.rot s) (nm s) left right
    (ch s (zero s)).φ_scalar nz
  exact (Probe.cut_iff s.limit n).mpr ⟨n.φ,n.φb,f,g,.inl ⟨rfl,rfl⟩,o,slow⟩

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.Ray.running
#print axioms SectorGap.AxisTest.Ray.probe
