import SectorGap.AxisWords
import SectorGap.RayUse

/-!
# The anomaly probe before the rest of the charge construction

Both versions use just the first entry at this point. In particular no
statement about mixed chiral–current correlators or two-point constancy
is needed to obtain the nonzero products.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open LatticeDag LatticeDag.FieldNodes

variable {P : Programme} {E : Euclid P} {tr : Trajectory} {R : Renormalization tr} {n : Names}

def Signal (R : Renormalization tr) (n : Names) : Prop := Three R n ∨ Ray R n

theorem Three.probe (h : Three R n) (same : Agrees P.R R) (l : LatticeFacts P E)
    (c : ClosedLeaves) (chosen : Chosen P E) (nm : Named P n)
    (zero : ∀ s, EnergyZero (P.limit s).T) (ch : Charges.ChiralLabels P) :
    Probe.Paths P.R n := by
  intro s
  obtain ⟨u,r⟩ := h (same.equiv s)
  have sc := (ch s (zero s)).φ_scalar
  have scalar : ∀ g j, (P.limit s).T.rot g ((P.limit s).read (![n.φ,n.φb] j)) =
      (P.limit s).read (![n.φ,n.φb] j) := by
    intro g j
    fin_cases j
    · change (P.limit s).T.rot g ((P.limit s).read n.φ) = (P.limit s).read n.φ
      rw [(nm s).φ]
      exact (sc _).1
    · change (P.limit s).T.rot g ((P.limit s).read n.φb) = (P.limit s).read n.φb
      rw [(nm s).φb]
      exact (sc _).2
  obtain ⟨f,g,o,slow⟩ := bump Recon.Smooth.exists_turn (l.points s)
    (built l c chosen s) (l.trans s) (l.rot s) n.φ n.φb scalar u.scalar_ne
    (r.scalar.extract (l.points s))
  exact (Probe.cut_iff s.limit n).mpr ⟨n.φ,n.φb,f,g,.inl ⟨rfl,rfl⟩,o,slow⟩

theorem Signal.probe (h : Signal R n) (same : Agrees P.R R) (l : LatticeFacts P E)
    (c : ClosedLeaves) (chosen : Chosen P E) (nm : Named P n)
    (zero : ∀ s, EnergyZero (P.limit s).T) (ch : Charges.ChiralLabels P) :
    Probe.Paths P.R n := by
  rcases h with f|r
  · exact f.probe same l c chosen nm zero ch
  · exact r.probe same l c chosen nm zero ch

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.Three.probe
#print axioms SectorGap.AxisTest.Signal.probe
