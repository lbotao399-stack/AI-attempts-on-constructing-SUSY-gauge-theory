import TcrHeat
import HcnError

/-!
# Testing concentration in one decomposition suffices for all
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace HeatLimit

open SectorMoments

variable {T : Theory} {D : Decomposition T} {m : ℕ}
variable {V ι : Type} [AddCommGroup V] [Module ℂ V]

theorem criterion : Criterion := by
  intro T D V ι g l m e h L b sp d
  constructor
  · exact fun s i j => (vanishing e h L b d s i j).2
  intro r i j ε hε
  obtain ⟨κ,u⟩ := Recon.heatExists
  filter_upwards [(r i j).eventually (gt_mem_nhds hε)] with q hq
  have a := spread_limit b sp d (h q) (L q (e i)) (L q (e j)) u
  obtain ⟨t,ht,hf⟩ := ((eventually_gt_atTop 0).and (a.eventually (gt_mem_nhds hq))).exists
  exact ⟨κ t,heat_mass u ht,hf⟩

theorem same_spread (b : Fields T) (sp : T.U.SpectrumIn forwardCone)
    (d : Decomposes D) {E : Decomposition T} (e : Decomposes E)
    (h : Fin m → Test) (W V : T.L) : spread D h W V = spread E h W V := by
  obtain ⟨κ,u⟩ := Recon.heatExists
  exact tendsto_nhds_unique (spread_limit b sp d h W V u) (spread_limit b sp e h W V u)

#print axioms HeatLimit.criterion
#print axioms HeatLimit.same_spread
end HeatLimit
