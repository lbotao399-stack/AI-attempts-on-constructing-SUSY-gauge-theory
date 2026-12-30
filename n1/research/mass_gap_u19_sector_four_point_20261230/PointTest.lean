import SectorFourth.Residual
import SectorFourth.Split

/-! Access to the joint mixture data at explicit free point configurations suffices. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
variable {P : Programme}

def pointData (n : ℕ) : Data := WickData samples (free (centre n))

theorem point_limit : Tendsto pointData atTop (𝓝 (graph freeValues)) := by
  have hl := wick_data_limit samples packet_limit
  rw [entries] at hl
  exact hl

def PointTest (T : Theory) : Prop := ∀ n, pointData n ∈ accessible T

theorem PointTest.witness (h : PointTest T) :
    ∃ p, Witness T p freeValues :=
  from_graph (pass h point_limit) obstruction

theorem point_sectors (h : ∀ s, EnergyZero (P.limit s).T → PointTest (P.limit s).T) :
    P.CumulantSectors := by
  apply cumulant_sectors
  intro s he
  obtain ⟨p,hp⟩ := (h s he).witness
  exact ⟨p,freeValues,hp⟩

#print axioms SectorFourth.pointData
#print axioms SectorFourth.point_limit
#print axioms SectorFourth.PointTest
#print axioms SectorFourth.PointTest.witness
#print axioms SectorFourth.point_sectors

end SectorFourth
end
