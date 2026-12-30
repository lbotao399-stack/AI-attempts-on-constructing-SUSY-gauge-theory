import DmLaw
import RkResultsProof
import RkEnd
import RkBridge

/-! Sector Theorem 5 from central indicator identities and two successive limits. -/
noncomputable section
open MeasureTheory Filter Topology Module
namespace SectorRank

theorem thermal5 : HeatTheorem5 := by
  intro Ω D m μ prob count K addK innerK complete J heat E addE innerE H addH innerH
    Q addQ modQ W addW modW φ fields modes
  exact theorem5 μ E H Q W φ (fun d p => heat_field (fields d p))
    (fun p => heat_modes (modes p))

#print axioms SectorRank.thermal5
end SectorRank
