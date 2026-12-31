import TcrClaim
import TexEnd
import HdcProj

/-!
# Heat kernels converge to the optimal unit-mass bound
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

theorem spread_limit : HeatSpreadClaim := by
  intro T D b sp d m h W V κ hk
  let y := productVector (whole T) h W V
  have e : Projects T.U y (proj T y : T.H) := ⟨fixed_proj y,fun _ a => test_proj a y⟩
  unfold spread
  rw [variance_identity b sp d h W V e]
  refine (((mixed sp hk y).norm.pow 2).sub_const _).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (four_two b h W V (κ t) (heat_mass hk ht)).symm

theorem glb : InfimumClaim := by
  intro T D b sp d m h W V
  refine ⟨?_,?_⟩
  · rintro _ ⟨f,hf,rfl⟩
    exact (variance b d h W V f hf).2.2.2
  intro x hx
  obtain ⟨κ,u⟩ := Recon.heatExists
  refine ge_of_tendsto (spread_limit b sp d h W V u) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact hx ⟨κ t,heat_mass u ht,rfl⟩

#print axioms HeatLimit.spread_limit
#print axioms HeatLimit.glb
end HeatLimit
