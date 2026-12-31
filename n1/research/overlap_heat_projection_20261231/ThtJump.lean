import ThtPhase
import Recon.Proof.Damping

/-!
# A quantitative bound on a single translation difference
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace HeatLimit

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {U : PoincareRep H} {κ : ℝ → Test}

theorem jump_bound (sp : U.SpectrumIn forwardCone) (hk : Recon.IsHeat κ)
    (a : E4) (z : H) {t : ℝ} (ht : 0 < t) :
    ‖Band.smear U (κ t) (U.trans a z - z)‖ ≤ length a * (1 / t) * ‖z‖ := by
  have eq : Band.smear U (κ t) (U.trans a z) =
      Band.smear U (SchwartzMap.compSubConstCLM ℂ a (κ t)) z := by
    rw [Band.smear_trans,Band.trans_smear]
    rfl
  rw [map_sub,eq,← Band.smear_sub]
  exact GoT.Proof.SymbolBound H U forwardCone Band.isClosed_forwardCone sp _ _
    (phase_heat hk ht a) z

theorem jump_zero (sp : U.SpectrumIn forwardCone) (hk : Recon.IsHeat κ)
    (a : E4) (z : H) :
    Tendsto (fun t => Band.smear U (κ t) (U.trans a z - z)) atTop (𝓝 0) := by
  have g : Tendsto (fun t : ℝ => length a * (1 / t) * ‖z‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := length a)).mul
      (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop (tendsto_id (α := ℝ)))).mul_const ‖z‖
  exact squeeze_zero_norm' (eventually_gt_atTop 0 |>.mono fun _ ht =>
    jump_bound sp hk a z ht) g

#print axioms HeatLimit.jump_bound
#print axioms HeatLimit.jump_zero
end HeatLimit
