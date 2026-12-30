import HtRows
import HtMixedClaim
import RkBundle

/-! Sector injectivity and infinite parity spaces from the GoT scalar comparisons. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
open GoT GoT.Theory SectorSpectrum CyclicSpectrum SectorRank
namespace SectorHeat

theorem joint : JointClaim := by
  intro T X I top m count S g μ U r u B a ha Y z h
  letI := r.2.1
  exact common_limit μ (fun i q => coefficient (T := T) U (Y i q)) z
    (fun i => heat_moments (comparison g μ U r u B a ha (Y i) (z i) (h i)))

theorem error_bound : ErrorClaim := by
  intro T X top m S g μ U r u B a ha Y z h
  letI := r.2.1
  have c := comparison g μ U r u B a ha Y z h
  obtain ⟨bound,moments⟩ := estimate14 μ U Y (propagate B a) _ z c
  exact ⟨bound,vanishing_error μ _ z moments⟩

theorem sectors : SectorClaim := by
  intro T Ω D top m count S g μ U r u B scale ha E addE innerE H addH innerH
    Q addQ modQ W addW modW φ fields modes
  letI := r.2.1
  exact thermal5 μ T.H U (propagate B scale) E H Q W φ
    (fun d p => field_rows u ha (fields d p))
    (fun p => mode_rows u ha (modes p))

theorem free_comparison : VacuumComparison := by
  intro T N B C a Y v W hv unit line mean mixed
  exact scalar_of_free C v W hv unit line mean mixed

#print axioms SectorHeat.joint
#print axioms SectorHeat.error_bound
#print axioms SectorHeat.sectors
#print axioms SectorHeat.free_comparison
end SectorHeat
