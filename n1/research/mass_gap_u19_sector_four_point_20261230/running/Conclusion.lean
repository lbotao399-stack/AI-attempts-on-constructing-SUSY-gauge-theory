import SectorRunning.Transport

/-! The lattice statement with all three exclusions and the mass gap, conditional on the listed nodes. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth
open scoped Classical
variable {M : Mixture}
variable {P : Programme} {tr tr' : Trajectory} {R : Renormalization tr} {R' : Renormalization tr'}

theorem finalNonfree (P : Programme)
    (c1 : Compactness) (c2 : Disintegration) (c3 : SectorExpansion) (c4 : SectorContinuation)
    (u02 : P.VacuumNonzero) (u04 : P.UniformBounds) (tie : P.Tie) (null : P.NullFields)
    (fields : P.FieldOperators) (e0 : P.VacuumEnergyZero) (loc : P.GradedLocality)
    (lor : P.LorentzRestored) (susy : P.Supercharges) (mult : P.CurrentMultiplet)
    (anom : P.AnomalyNonzero) (stress : P.StressTranslates) (curl : P.Curl)
    (rotc : P.RotationsOnCohomology) (exp : P.Expansion) (ring : P.Ring)
    (xi : P.XiNonzero) (all : P.FieldsInSectors)
    (ha : Approximation) (hp : TwoPoint) (hc : Products)
    (hu : RunningInput P) (hv : ShortDistanceInput P) : FinalNonfree :=
  finalNonfree_of_nodes P c1 c2 c3 c4 u02 u04 tie null fields e0 loc lor susy mult anom
    stress curl rotc exp ring xi all (both ha hp hc tie fields lor hu hv)

#print axioms SectorRunning.finalNonfree

end SectorRunning
end
