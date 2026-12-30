import SectorFourth.Short
import SectorFourth.Products

/-! From fourteen selected finite lattice quantities to failure of the Gaussian identity in almost every sector. -/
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

theorem grid_points (hp : Products) (ht : P.Tie) (hf : P.FieldOperators)
    (hl : P.LorentzRestored) (hu : ShortDistanceInput P) (s : Selection P.R)
    (he : EnergyZero (P.limit s).T) : PointTest (P.limit s).T := by
  intro n
  obtain ⟨b,hb⟩ := hu s he n
  apply Bumps.access b
  intro k
  obtain ⟨p,h⟩ := hb k
  exact pass (fun q => tie_access hp ht hf hl s he (p q)) ((grid_iff s p _).mp h)

theorem grid_cumulant (hp : Products) (ht : P.Tie) (hf : P.FieldOperators)
    (hl : P.LorentzRestored) (hu : ShortDistanceInput P) : P.CumulantSectors :=
  point_sectors (grid_points hp ht hf hl hu)

theorem grid_nonfree (hp : Products) (ht : P.Tie) (hf : P.FieldOperators)
    (hl : P.LorentzRestored) (hu : ShortDistanceInput P)
    (hr : P.RunningSectors) : P.NonfreeSectors :=
  Programme.nonfreeSectors P hr (grid_cumulant hp ht hf hl hu)

#print axioms SectorFourth.grid_points
#print axioms SectorFourth.grid_cumulant
#print axioms SectorFourth.grid_nonfree

end SectorFourth
end
